import OSGFull.LocalBranch
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type}
abbrev Aux (g : Cell A B) := Fin (width g) × Index
def put (g : Cell A B) (u : Aux g → ℝ) : Image A B :=
  ∑ j, u (j,(0,0)) • column ⟨g,j⟩
def border (x : Image A B) (z : Lift A B) (g : Cell A B) :
    (Aux g → ℝ) →ₗ[ℝ] (Aux g → ℝ) where
  toFun u e := jac x z ⟨g,e.1⟩ (read ⟨g,e.1⟩ (put g u),fun t => u (e.1,t)) e.2
  map_add' u v := by
    have he : put g (u+v) = put g u + put g v := by simp [put,add_smul,Finset.sum_add_distrib]
    funext e
    rw [he,map_add,show (read ⟨g,e.1⟩ (put g u) + read ⟨g,e.1⟩ (put g v),
      fun t => (u+v) (e.1,t)) = (read ⟨g,e.1⟩ (put g u),fun t => u (e.1,t)) +
        (read ⟨g,e.1⟩ (put g v),fun t => v (e.1,t)) by rfl,map_add]
    rfl
  map_smul' s u := by
    have he : put g (s • u) = s • put g u := by simp [put,Finset.smul_sum,smul_smul]
    funext e
    rw [he,map_smul,show (s • read ⟨g,e.1⟩ (put g u),fun t => (s • u) (e.1,t)) =
      s • (read ⟨g,e.1⟩ (put g u),fun t => u (e.1,t)) by rfl,map_smul]
    rfl

def test (x : Image A B) (z : Lift A B) (g : Cell A B) :=
  (LinearMap.toMatrix' (border x z g)).det

variable {x : Image A B} {z : Lift A B} {g : Cell A B}

theorem bijective (h : test x z g ≠ 0) : Function.Bijective (border x z g) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have he : (LinearMap.toMatrix' (border x z g)).mulVec = border x z g :=
    funext (LinearMap.toMatrix'_mulVec _)
  rw [← he]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

theorem full_rank (h : test x z g ≠ 0) (i : Fin (width g)) :
    finrank ℝ (LinearMap.range (jac x z ⟨g,i⟩).toLinearMap) = 12 := by
  have hs : Function.Surjective (jac x z ⟨g,i⟩).toLinearMap := by
    intro v
    obtain ⟨u,hu⟩ := (bijective h).2 (fun e => v e.2)
    exact ⟨(read ⟨g,i⟩ (put g u),fun t => u (i,t)),funext fun j => congrFun hu (i,j)⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top]
  simp [Depth,Index]

theorem hidden_rank (h : test x z g ≠ 0) (i : Fin (width g))
    (hr : regular (read ⟨g,i⟩ x,z ⟨g,i⟩)) (hc : compatible (read ⟨g,i⟩ x,z ⟨g,i⟩)) :
    finrank ℝ (LinearMap.range (restricted (jac x z ⟨g,i⟩)).toLinearMap) = 11 := by
  let D := (restricted (jac x z ⟨g,i⟩)).toLinearMap
  let e : Depth := fun _ => 1
  have he : D e = 0 :=
    vertical scaling ((lift _ hr).mpr hc) (f_smooth.differentiable (by simp) _).hasFDerivAt
  have hn : e ≠ 0 := fun h0 => one_ne_zero (congrFun h0 (0,0))
  have hk : LinearMap.ker D = Submodule.span ℝ {e} := by
    apply le_antisymm _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
    intro v hv
    let b := v - v (0,0) • e
    have hb : D b = 0 := by simp [b,he,show D v = 0 from hv]
    let u : Aux g → ℝ := fun c => if c.1 = i then b c.2 else 0
    have hu : put g u = 0 := by simp [put,u,b,e]
    have hz : border x z g u = 0 := by
      funext ⟨j,t⟩
      change jac x z ⟨g,j⟩ (read ⟨g,j⟩ (put g u),fun k => u (j,k)) t = 0
      rw [hu,map_zero]
      by_cases hj : j = i
      · subst j
        simp only [u,if_true]
        exact congrFun hb t
      · rw [show (fun k => u (j,k)) = (0:Depth) by funext; simp [u,hj],
            Prod.mk_zero_zero,map_zero,Pi.zero_apply]
    have hu0 := (bijective h).1 (hz.trans (map_zero _).symm)
    refine Submodule.mem_span_singleton.mpr ⟨v (0,0),?_⟩
    have hb0 : b = 0 := funext fun j => by simpa [u] using congrFun hu0 (i,j)
    exact (sub_eq_zero.mp hb0).symm
  have hm := D.finrank_range_add_finrank_ker
  rw [hk,finrank_span_singleton hn,show finrank ℝ Depth = 12 by simp [Depth,Index]] at hm
  change finrank ℝ (LinearMap.range D) = 11
  omega
end OSG.LocalFamily
