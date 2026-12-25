import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The parallel rig model: centered horizontal tracks = baseline vector
times positive inverse depths. The sign of the baseline is absorbed in b. -/
noncomputable section
namespace ObsGeom
open scoped RealInnerProductSpace
variable {I Y : Type*} [Fintype I] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def aggregate (A : I → Y) (r : I → ℝ) : Y := ∑ j, r j • A j
def trackError (A : I → Y) (r : I → ℝ) (b : Y) := ∑ j, ‖A j - r j • b‖^2
def positiveUnit (r : I → ℝ) := (∀ j, 0 < r j) ∧ ∑ j, (r j)^2 = 1

theorem track_split (A : I → Y) (r : I → ℝ) (b : Y) (hr : ∑ j, (r j)^2 = 1) :
    trackError A r b = (∑ j, ‖A j‖^2) - ‖aggregate A r‖^2 + ‖aggregate A r - b‖^2 := by
  have h (j : I) : ‖A j - r j • b‖^2 =
      ‖A j‖^2 - 2 * ⟪r j • A j,b⟫ + (r j)^2 * ‖b‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  unfold trackError
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr,
      ← Finset.mul_sum, ← sum_inner, norm_sub_sq_real]
  unfold aggregate
  ring

theorem track_optimal (A : I → Y) (r : I → ℝ) (b : Y) (hr : positiveUnit r) :
    (∀ q, positiveUnit q → ∀ c, trackError A r b ≤ trackError A q c) ↔
    (b = aggregate A r ∧ ∀ q, positiveUnit q → ‖aggregate A q‖^2 ≤ ‖aggregate A r‖^2) := by
  constructor
  · intro h
    have hb := h r hr (aggregate A r)
    rw [track_split _ _ _ hr.2, track_split _ _ _ hr.2, sub_self, norm_zero] at hb
    have he : b = aggregate A r := by
      by_contra hne
      have hpos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      linarith
    refine ⟨he,fun q hq => ?_⟩
    have hp := h q hq (aggregate A q)
    rw [track_split _ _ _ hr.2, track_split _ _ _ hq.2, he, sub_self, sub_self, norm_zero] at hp
    linarith
  · rintro ⟨rfl,h⟩ q hq c
    rw [track_split _ _ _ hr.2, track_split _ _ _ hq.2, sub_self, norm_zero]
    linarith [h q hq, sq_nonneg ‖aggregate A q - c‖]

theorem opposed_tracks {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r^2+s^2=1) :
    (r-s)^2 < 1 := by nlinarith [mul_pos hr hs]
end ObsGeom
