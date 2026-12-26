import OSGFull.AugRows
noncomputable section
open Matrix ObsGeom OSG.Many
namespace OSG.Aug
variable {I R : Type} [Fintype R] [DecidableEq R]

def table (g : R → I) (f : R → Option (Fin 3)) (z : I → ℝ) (C u : I → V3) : Matrix R R ℝ :=
  Matrix.of fun i j => (f j).elim (z (g i) + u (g i) ⬝ᵥ C (g i)) (u (g i))

theorem actual_minor (a : I → View) (g : R → I) (f : R → Option (Fin 3)) :
    ((Minors.append (axes a) (offsets a)).submatrix g f).det =
    (table g f (fun i => (a i).z) (fun i => (a i).C) (axis ∘ a)).det := rfl

theorem along_centers (g : R → I) (f : R → Option (Fin 3)) (hf : Function.Injective f)
    (z : I → ℝ) (C v u : I → V3) :
    ∃ b : ℝ, ∀ t : ℝ, (table g f z (C+t • v) u).det =
      (table g f z C u).det + t*b := by
  let A := table g f z C u
  by_cases he : none ∈ Set.range f
  · obtain ⟨j,hj⟩ := he
    let q := fun i => u (g i) ⬝ᵥ v (g i)
    refine ⟨(A.updateCol j q).det,fun t => ?_⟩
    have eq : table g f z (C+t • v) u =
        A.updateCol j ((fun i => A i j)+t • q) := by
      ext i k
      by_cases hk : k=j
      · subst k
        simp [table,hj,A,q,dotProduct_add,dotProduct_smul,add_assoc]
      have hn : f k ≠ none := fun en => hk (hf (en.trans hj.symm))
      rw [updateCol_ne hk]
      cases h : f k with
      | none => contradiction
      | some _ => simp [table,h,A]
    rw [eq,det_updateCol_add,det_updateCol_smul,updateCol_eq_self]
  refine ⟨0,fun t => ?_⟩
  rw [mul_zero,add_zero]
  congr 1
  ext i j
  cases h : f j with
  | none => exact (he ⟨j,h⟩).elim
  | some _ => simp [table,h]

theorem along_axis (g : R → I) (hg : Function.Injective g) (f : R → Option (Fin 3))
    (z : I → ℝ) (C u v : I → V3) (a : I) (hv : ∀ i, i ≠ a → v i = 0) :
    ∃ b : ℝ, ∀ t : ℝ, (table g f z C (u+t • v)).det =
      (table g f z C u).det + t*b := by
  let A := table g f z C u
  have same (i j) (hi : g i ≠ a) (t : ℝ) : table g f z C (u+t • v) i j = A i j := by
    simp [A,table,hv _ hi]
  by_cases he : a ∈ Set.range g
  · obtain ⟨k,hk⟩ := he
    let q := fun j => (f j).elim (v (g k) ⬝ᵥ C (g k)) (v (g k))
    refine ⟨(A.updateRow k q).det,fun t => ?_⟩
    have eq : table g f z C (u+t • v) =
        A.updateRow k (A k+t • q) := by
      ext i j
      by_cases hi : i=k
      · subst i
        cases h : f j <;>
          simp [table,h,A,q,add_dotProduct,smul_dotProduct,add_assoc]
      rw [updateRow_ne hi]
      exact same _ _ (fun e => hi (hg (e.trans hk.symm))) t
    rw [eq,det_updateRow_add,det_updateRow_smul,updateRow_eq_self]
  refine ⟨0,fun t => ?_⟩
  rw [mul_zero,add_zero]
  exact congrArg Matrix.det (Matrix.ext fun i j => same i j (fun h => he ⟨i,h⟩) t)

end OSG.Aug
