import Observable.Access
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Observable
noncomputable section
open Module
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]

theorem cut_by_scale (a : V →ₗ[ℝ] ℝ) (x : V) (h : a x≠0) :
    1+finrank ℝ (LinearMap.ker a) = finrank ℝ V := by
  have hr : LinearMap.range a=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨(t/a x) • x,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h]
  have e := LinearMap.finrank_range_add_finrank_ker a
  rw [hr] at e
  simpa using e

theorem shape_nullity (A : V →ₗ[ℝ] W) (n c r : ℕ)
    (dim : finrank ℝ V=3*n) (rank : finrank ℝ (LinearMap.range A)=r)
    (hz : 3*c≤finrank ℝ (LinearMap.ker A)) :
    (3*(n-c)+r)+(finrank ℝ (LinearMap.ker A)-3*c)=6*(n-c) := by
  have h := A.finrank_range_add_finrank_ker
  omega

theorem merge_dimension (U T : Submodule ℝ V) :
    finrank ℝ (↥(U ⊔ T)) = finrank ℝ U + finrank ℝ T - finrank ℝ (↥(U ⊓ T)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U T
  omega

theorem data_rank (B U : Submodule ℝ V) :
    finrank ℝ (↥(B ⊔ U)) - finrank ℝ U =
    finrank ℝ B - finrank ℝ (↥(B ⊓ U)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq B U
  omega

theorem rank_refinement (U T : Submodule ℝ V) (h : U ≤ T) :
    finrank ℝ U ≤ finrank ℝ T := Submodule.finrank_mono h

end
end Observable
