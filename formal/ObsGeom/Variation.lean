import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import ObsGeom.Optimality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Smooth-curve consequences of a solution, and a nonattainment example. -/
noncomputable section
namespace ObsGeom
open scoped RealInnerProductSpace Topology
open Filter
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem first_variation (y : Y) {g : ℝ → Y} {v : Y} {s : ℝ}
    (hg : HasDerivAt g v s) :
    HasDerivAt (fun t => ‖y-g t‖^2) (-2*⟪y-g s,v⟫) s := by
  have h := (hg.const_sub y).norm_sq
  rw [inner_neg_right, mul_neg, ← neg_mul] at h
  exact h

theorem best_stationary (M : Set Y) {y p v : Y} (g : ℝ → Y)
    (hbest : Best M y p) (h0 : g 0 = p) (hg : HasDerivAt g v 0)
    (feasible : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ M) :
    ⟪y-p,v⟫ = 0 := by
  have hm : IsLocalMin (fun t => ‖y-g t‖^2) 0 := by
    filter_upwards [feasible] with t ht
    rw [h0]
    exact hbest.2 _ ht
  have he := hm.hasDerivAt_eq_zero (first_variation y hg)
  rw [h0] at he
  linarith

/-- g' is a specified velocity field along the curve. -/
theorem second_variation (y : Y) (g v : ℝ → Y) (a : Y) (s : ℝ)
    (hg : HasDerivAt g (v s) s) (hv : HasDerivAt v a s) :
    HasDerivAt (fun t => -2*⟪y-g t,v t⟫) (2*(‖v s‖^2 - ⟪y-g s,a⟫)) s := by
  have h := (HasDerivAt.inner ℝ (hg.const_sub y) hv).const_mul (-2:ℝ)
  rw [inner_neg_left, real_inner_self_eq_norm_sq] at h
  convert h using 1
  ring

/-- Rectified cameras with fixed positive baseline b and finite positive depth. -/
theorem disparity_iff {b d : ℝ} (hb : 0 < b) :
    (∃ z : ℝ, 0 < z ∧ d = b / z) ↔ 0 < d := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact div_pos hb hz
  · intro hd
    exact ⟨b/d, div_pos hb hd, by field_simp⟩

/-- A zero measured disparity has no nearest positive feasible disparity. -/
theorem disparity_no_min {b : ℝ} (hb : 0 < b) :
    ¬ ∃ d : ℝ, (∃ z : ℝ, 0 < z ∧ d = b / z) ∧
      ∀ d' : ℝ, (∃ z : ℝ, 0 < z ∧ d' = b / z) → d^2 ≤ d'^2 := by
  rintro ⟨d,hd,h⟩
  have hp := (disparity_iff hb).mp hd
  have hq := h (d/2) ((disparity_iff hb).mpr (by linarith))
  nlinarith [sq_pos_of_pos hp]

/-- The boundary can be unique despite a vanishing quadratic term. -/
theorem parabola_boundary {x : ℝ} (hx : x ≠ 0) :
    ((1:ℝ)/2)^2 < x^2 + (x^2-1/2)^2 := by
  nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 hx)]
end ObsGeom
