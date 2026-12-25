import ObsGeom.Linear
import Mathlib.Tactic.Module

noncomputable section
namespace ObsGeom
open LinearMap Module
open scoped RealInnerProductSpace
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A possibly redundant constraint system admits multipliers for every
consistent right-hand side. No inverse of a singular Gram matrix is assumed. -/
theorem gram_range (N : Y →ₗ[ℝ] Z) (S : Y →ₗ[ℝ] Y)
    (hs : ∀ x, x ≠ 0 → 0 < ⟪x, S x⟫) :
    range (N ∘ₗ S ∘ₗ adjoint N) = range N := by
  let A := N ∘ₗ S ∘ₗ adjoint N
  have hk : ker A = ker (adjoint N) := by
    ext x
    rw [mem_ker, mem_ker]
    change N (S (adjoint N x)) = 0 ↔ _
    constructor
    · intro h
      by_contra hn
      have hh := hs (adjoint N x) hn
      rw [adjoint_inner_left, h, inner_zero_right] at hh
      exact (lt_irrefl 0) hh
    · intro h
      rw [h, map_zero, map_zero]
  have h0 := A.finrank_range_add_finrank_ker
  rw [hk] at h0
  have h1 := normal_count N
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact ⟨S (adjoint N x), rfl⟩
  · change finrank ℝ (range A) = _
    omega

theorem multiplier_exists (N : Y →ₗ[ℝ] Z) (S : Y →ₗ[ℝ] Y)
    (hs : ∀ x, x ≠ 0 → 0 < ⟪x, S x⟫) (e : Y) (b : Z) (hb : b ∈ range N) :
    ∃ l, N (S (adjoint N l)) = N e - b := by
  have hv := (range N).sub_mem (show N e ∈ range N from ⟨e,rfl⟩) hb
  rw [← gram_range N S hs] at hv
  exact hv

def energy (W : Y →ₗ[ℝ] Y) (v : Y) : ℝ := ⟪v, W v⟫

omit [FiniteDimensional ℝ Y] in
theorem energy_split (W : Y →ₗ[ℝ] Y) (x y : Y)
    (symm : ∀ a b, ⟪a, W b⟫ = ⟪b, W a⟫) (h : ⟪y, W x⟫ = 0) :
    energy W (x + y) = energy W x + energy W y := by
  unfold energy
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, symm x y, h]
  simp

/-- Weighted affine projection. The Lagrange multiplier need not be unique.
The projected observation is the strict minimizer over the affine feasible set. -/
theorem affine_step (N : Y →ₗ[ℝ] Z) (W S : Y →ₗ[ℝ] Y)
    (inv : ∀ v, W (S v) = v)
    (symm : ∀ a b, ⟪a, W b⟫ = ⟪b, W a⟫)
    (pos : ∀ v, v ≠ 0 → 0 < ⟪v, W v⟫)
    (e : Y) (b l : Z) (hl : N (S (adjoint N l)) = N e - b) :
    let d := e - S (adjoint N l)
    N d = b ∧ ∀ v, N v = b → v ≠ d → energy W (e - d) < energy W (e - v) := by
  let d := e - S (adjoint N l)
  have hd : N d = b := by unfold d; rw [map_sub, hl, sub_sub_cancel]
  refine ⟨hd, ?_⟩
  intro v hv hne
  change v ≠ d at hne
  change energy W (e - d) < _
  have hnorm : W (e - d) = adjoint N l := by unfold d; rw [sub_sub_cancel, inv]
  have ho : ⟪d-v, W (e-d)⟫ = 0 := by
    rw [hnorm, adjoint_inner_right, map_sub, hd, hv, sub_self, inner_zero_left]
  have hpos : 0 < energy W (d-v) := pos _ (sub_ne_zero.mpr (Ne.symm hne))
  rw [show e - v = (e-d) + (d-v) by abel, energy_split W _ _ symm ho]
  exact lt_add_of_pos_right _ hpos

/-- For a complete normal system, the projected increment lies in the image of J. -/
theorem gn_step (J : X →ₗ[ℝ] Y) (N : Y →ₗ[ℝ] Z)
    (valid : ∀ x, N (J x) = 0)
    (degrees : finrank ℝ (range J) + finrank ℝ (range N) = finrank ℝ Y)
    (e : Y) (l : Z) (hl : N (adjoint N l) = N e) :
    (range J).starProjection e = e - adjoint N l := by
  have h := (complete_iff J N valid).mpr degrees
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [h, mem_ker, map_sub, hl, sub_self]
  · intro w hw
    rw [h] at hw
    rw [sub_sub_cancel, adjoint_inner_left, show N w = 0 from hw, inner_zero_right]

omit [FiniteDimensional ℝ Y] in
/-- The one-normal case, with the zero-normal case explicitly excluded. -/
theorem one_normal (e n : Y) (hn : n ≠ 0) :
    (ℝ ∙ n)ᗮ.starProjection e = e - (⟪n,e⟫ / ⟪n,n⟫) • n := by
  have h : ⟪n,n⟫ ≠ 0 := fun h0 => hn (inner_self_eq_zero.mp h0)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, div_mul_cancel₀ _ h, sub_self]
  · rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- Newton's local elimination of the depth differential using an invertible
subsystem, written as a block linear equation. -/
theorem implicit_test (D : X ≃ₗ[ℝ] X) (U : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Z)
    (B : Y →ₗ[ℝ] Z) (v : Y) :
    (∃ s, D s + U v = 0 ∧ A s + B v = 0) ↔ B v - A (D.symm (U v)) = 0 := by
  constructor
  · rintro ⟨s,h,h'⟩
    have hs : s = -D.symm (U v) := by
      apply D.injective
      rw [map_neg, D.apply_symm_apply]
      exact add_eq_zero_iff_eq_neg.mp h
    rw [hs, map_neg, neg_add_eq_sub] at h'
    exact h'
  · intro h
    exact ⟨-D.symm (U v), by rw [map_neg, D.apply_symm_apply, neg_add_cancel],
      by rw [map_neg, neg_add_eq_sub, h]⟩
end ObsGeom
