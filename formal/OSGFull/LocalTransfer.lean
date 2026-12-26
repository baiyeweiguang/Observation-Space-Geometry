import OSGFull.LocalReplica
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type}

def minorValue {n : ℕ} (x : Fin n → Pixel) (z : Fin n → Depth) (v : Fin n → Fin n → Pixel) :=
  (Matrix.of fun i j : Fin n × Index =>
    let u := fun t : Fin n × Index => if t = j then (1:ℝ) else 0
    fderiv ℝ F (x i.1,z i.1)
      (∑ k, u (k,(0,0)) • v i.1 k,fun t => u (i.1,t)) i.2).det

theorem formula (s : Model A B) (g : Cell A B) :
    checkDet g (samples s) = minorValue
      (fun i => read ⟨g,i⟩ (picture (samples s))) (fun i => crop ⟨g,i⟩ (logZ (samples s)))
      (fun i j => read ⟨g,i⟩ (column ⟨g,j⟩)) := by
  unfold checkDet test minorValue
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [border,LinearMap.coe_mk,AddHom.coe_mk,jac,put,map_sum,map_smul,cropAll,Matrix.of_apply]

theorem minor_congr {n m : ℕ} (e : n = m)
    (x : Fin n → Pixel) (z : Fin n → Depth) (v : Fin n → Fin n → Pixel)
    (x' : Fin m → Pixel) (z' : Fin m → Depth) (v' : Fin m → Fin m → Pixel)
    (hx : ∀ i, x i = x' (Fin.cast e i)) (hz : ∀ i, z i = z' (Fin.cast e i))
    (hv : ∀ i j, v i j = v' (Fin.cast e i) (Fin.cast e j)) :
    minorValue x z v = minorValue x' z' v' := by
  subst m
  rw [show x = x' from funext hx,show z = z' from funext hz,show v = v' from funext fun i => funext (hv i)]

theorem same_test (s : Model Unit Unit) (g : Cell A B) :
    checkDet g (samples (clone s)) = checkDet (foldCell g) (samples s) := by
  rw [formula,formula]
  exact minor_congr (same_width g) _ _ _ _ _ _
    (fun i => (same_pixels s ⟨g,i⟩).1) (fun i => (same_pixels s ⟨g,i⟩).2)
    (same_column g)

theorem transfer (s : Model Unit Unit) (h : ∀ i, check i s ≠ 0)
    (j : Cell A B ⊕ Row A B) : check j (clone s) ≠ 0 := by
  cases j with
  | inl g => exact (same_test s g).trans_ne (h (.inl (foldCell g)))
  | inr r => exact (same_area s r).trans_ne (h (.inr (foldRow r)))
end OSG.LocalFamily
