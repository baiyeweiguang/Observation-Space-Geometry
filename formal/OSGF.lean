import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Observation-Space Galerkin Flow (OSGF)

The progress calculation uses the real inner product selected for covectors.
The quadratic model can use a different space and a different operator.
All results use exact arithmetic. Conjugacy is an explicit hypothesis.
-/

namespace OSGF
noncomputable section
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clipped remaining progress. A zero velocity gives progress zero. -/
def progress (a b : E) (T : ℝ) : ℝ :=
  min (max 0 (⟪a, b⟫ / ‖b‖ ^ 2)) T

def drift (a b : E) (T : ℝ) : ℝ :=
  ‖a - progress a b T • b‖ / ‖a‖

def rate (a b : E) (T : ℝ) : ℝ := 1 - drift a b T / 4

def forcing (a b : E) (T : ℝ) : E :=
  a + ((rate a b T - 1) * progress a b T) • b

theorem progress_mem (a b : E) {T : ℝ} (hT : 0 ≤ T) :
    progress a b T ∈ Set.Icc 0 T :=
  ⟨le_min (le_max_left _ _) hT, min_le_right _ _⟩

/-- The normal inequality includes both endpoints of the feasible interval. -/
theorem progress_normal (a b : E) {T s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    (s - progress a b T) * (⟪a, b⟫ - progress a b T * ‖b‖ ^ 2) ≤ 0 := by
  by_cases hb : b = 0
  · simp [hb]
  have hp : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) 2
  unfold progress
  by_cases hz : ⟪a, b⟫ / ‖b‖ ^ 2 ≤ 0
  · rw [max_eq_left hz, min_eq_left (hs.1.trans hs.2), sub_zero, zero_mul, sub_zero]
    apply mul_nonpos_of_nonneg_of_nonpos hs.1
    simpa only [zero_mul] using (div_le_iff₀ hp).mp hz
  rw [max_eq_right (le_of_not_ge hz)]
  by_cases ht : ⟪a, b⟫ / ‖b‖ ^ 2 ≤ T
  · rw [min_eq_left ht, div_mul_cancel₀ _ hp.ne', sub_self, mul_zero]
  rw [min_eq_right (le_of_not_ge ht)]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2)
    (sub_nonneg.mpr ((le_div_iff₀ hp).mp (le_of_not_ge ht)))

/-- A quantitative minimization statement, strict away from the minimizer
when the velocity is nonzero. -/
theorem progress_optimal (a b : E) {T s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ‖a - progress a b T • b‖ ^ 2 + (s - progress a b T) ^ 2 * ‖b‖ ^ 2 ≤
      ‖a - s • b‖ ^ 2 := by
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [progress_normal a b hs]

/-- The rate is computed from the actual clipped progress. The positive
pairing means strict descent when a is the negative endpoint gradient. -/
theorem feedback_descent (a b : E) {T : ℝ} (hT : 0 ≤ T) (ha : a ≠ 0) :
    drift a b T ∈ Set.Icc 0 1 ∧ rate a b T ∈ Set.Icc (3 / 4) 1 ∧
    0 < rate a b T * ‖a‖ ^ 2 ∧ rate a b T * ‖a‖ ^ 2 ≤ ⟪a, forcing a b T⟫ := by
  have zero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hp := progress_optimal a b zero
  rw [zero_smul, sub_zero] at hp
  have hn : ‖a - progress a b T • b‖ ≤ ‖a‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hp
  have hd : drift a b T ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), (div_le_one (norm_pos_iff.mpr ha)).mpr hn⟩
  have hr : rate a b T ∈ Set.Icc (3 / 4) 1 := by
    unfold rate
    constructor <;> linarith only [hd.1, hd.2]
  have hw : progress a b T * ⟪a, b⟫ ≤ ‖a‖ ^ 2 := by
    have hv := sq_nonneg ‖a - progress a b T • b‖
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hv
    linarith only [hv, progress_normal a b zero]
  refine ⟨hd, hr, mul_pos (lt_of_lt_of_le (by norm_num) hr.1)
    (pow_pos (norm_pos_iff.mpr ha) 2), ?_⟩
  rw [forcing, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hr.2)]

/-- Quadratic decrease in the squared-error normalization. -/
def Q (A : E →ₗ[ℝ] E) (h d : E) : ℝ := 2 * ⟪d, h⟫ - ⟪d, A d⟫

variable {A : E →ₗ[ℝ] E}

/-- Exact remaining loss from using a nonoptimal coefficient on one direction. -/
theorem direction_gain (h d p : E) (s : ℝ)
    (hsym : ∀ x y, ⟪x, A y⟫ = ⟪y, A x⟫) (hp : 0 < ⟪p, A p⟫) :
    Q A h (d + s • p) - Q A h d =
      ⟪p, h - A d⟫ ^ 2 / ⟪p, A p⟫ -
        ⟪p, A p⟫ * (s - ⟪p, h - A d⟫ / ⟪p, A p⟫) ^ 2 := by
  calc
    _ = 2 * s * ⟪p, h - A d⟫ - s ^ 2 * ⟪p, A p⟫ := by
      simp only [Q, map_add, map_smul, inner_add_left, inner_add_right,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [hsym d p]
      ring
    _ = _ := by
      field_simp
      ring

theorem direction_optimal (h d p : E)
    (hsym : ∀ x y, ⟪x, A y⟫ = ⟪y, A x⟫) (hp : 0 < ⟪p, A p⟫) :
    IsGreatest (Set.range fun s : ℝ => Q A h (d + s • p) - Q A h d)
      (⟪p, h - A d⟫ ^ 2 / ⟪p, A p⟫) := by
  constructor
  · refine ⟨⟪p, h - A d⟫ / ⟪p, A p⟫, ?_⟩
    dsimp only
    rw [direction_gain h d p _ hsym hp, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]
  · rintro _ ⟨s, rfl⟩
    dsimp only
    rw [direction_gain h d p s hsym hp]
    exact sub_le_self _ (mul_nonneg hp.le (sq_nonneg _))

variable {ι : Type*} [Fintype ι]

/-- The Galerkin point in a finite family of conjugate directions. -/
def expansion (A : E →ₗ[ℝ] E) (h : E) (p : ι → E) : E :=
  ∑ i, (⟪p i, h⟫ / ⟪p i, A (p i)⟫) • p i

theorem expansion_mem (A : E →ₗ[ℝ] E) (h : E) (p : ι → E) :
    expansion A h p ∈ Submodule.span ℝ (Set.range p) := by
  unfold expansion
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (h : E) (p : ι → E)
    (hpos : ∀ i, 0 < ⟪p i, A (p i)⟫)
    (hconj : ∀ i j, i ≠ j → ⟪p i, A (p j)⟫ = 0)

include hpos hconj in
theorem galerkin_residual {v : E} (hv : v ∈ Submodule.span ℝ (Set.range p)) :
    ⟪v, h - A (expansion A h p)⟫ = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [inner_sub_right, sub_eq_zero]
    simp only [expansion, map_sum, inner_sum, map_smul, real_inner_smul_right]
    rw [Finset.sum_eq_single i]
    · exact (div_mul_cancel₀ _ (hpos i).ne').symm
    · intro j _ hji
      rw [hconj i j (Ne.symm hji), mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, zero_add]
  | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]

include hpos hconj in
/-- Conjugate directions add their gains without cross terms. -/
theorem galerkin_gain :
    Q A h (expansion A h p) = ∑ i, ⟪p i, h⟫ ^ 2 / ⟪p i, A (p i)⟫ := by
  have hz := galerkin_residual h p hpos hconj (expansion_mem A h p)
  rw [inner_sub_right, sub_eq_zero] at hz
  calc
    _ = ⟪expansion A h p, h⟫ := by rw [Q, ← hz]; ring
    _ = _ := by
      rw [expansion, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left]
      ring

include hpos hconj in
theorem galerkin_gap (hsym : ∀ x y, ⟪x, A y⟫ = ⟪y, A x⟫)
    {d : E} (hd : d ∈ Submodule.span ℝ (Set.range p)) :
    Q A h (expansion A h p) - Q A h d =
      ⟪d - expansion A h p, A (d - expansion A h p)⟫ := by
  have hz := galerkin_residual h p hpos hconj
    ((Submodule.span ℝ (Set.range p)).sub_mem hd (expansion_mem A h p))
  simp only [inner_sub_left, inner_sub_right] at hz
  simp only [Q, map_sub, inner_sub_left, inner_sub_right]
  rw [hsym (expansion A h p) d]
  linarith only [hz]

include hpos hconj in
theorem galerkin_optimal (hsym : ∀ x y, ⟪x, A y⟫ = ⟪y, A x⟫)
    (hA : ∀ x, 0 ≤ ⟪x, A x⟫) :
    IsGreatest (Q A h '' (Submodule.span ℝ (Set.range p) : Set E))
      (∑ i, ⟪p i, h⟫ ^ 2 / ⟪p i, A (p i)⟫) := by
  rw [← galerkin_gain h p hpos hconj]
  constructor
  · exact ⟨expansion A h p, expansion_mem A h p, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    apply sub_nonneg.mp
    rw [galerkin_gap h p hpos hconj hsym hd]
    exact hA _

end
end OSGF
