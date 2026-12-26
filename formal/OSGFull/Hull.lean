import ObsGeom.SpectrumAlgebra
import Mathlib.Analysis.Convex.Topology
noncomputable section
open ObsGeom
namespace OSG.Profiles
variable {I J Y : Type} [Fintype I] [Fintype J]

theorem closed_hull (A : Set (I → ℝ)) (x : I → ℝ) (t : ℝ) :
    saBelow (closedConvexHull ℝ A) x t ↔ saBelow A x t := by
  constructor
  · rintro ⟨a,ha,hlt⟩
    by_contra h
    let f := fun c => saEval c x
    have hf : IsLinearMap ℝ f := by
      refine ⟨fun u v => sa_add u v x,fun c v => ?_⟩
      simp [f,saEval,Finset.mul_sum,mul_assoc]
    have hc : Continuous f := by unfold f saEval; fun_prop
    have hs : A ⊆ {v | t ≤ f v} :=
      fun v hv => le_of_not_gt fun hx => h ⟨v,hv,hx⟩
    exact (not_lt.mpr (closedConvexHull_min hs (convex_halfSpace_ge hf t)
      (isClosed_le continuous_const hc) ha)) hlt
  · rintro ⟨a,ha,hlt⟩
    exact ⟨a,subset_closedConvexHull ha,hlt⟩

theorem eliminated_hull (A : Set (I × J → ℝ)) (g : Y → J → ℝ) (x : I → ℝ) (t : ℝ) :
    saBelow (closedConvexHull ℝ (saHide A g)) x t ↔ ∃ u, saBelow A (saOuter x (g u)) t :=
  (closed_hull _ _ _).trans (sa_hidden _ _ _ _)
end OSG.Profiles
