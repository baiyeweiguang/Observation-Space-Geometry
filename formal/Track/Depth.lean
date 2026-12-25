import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! One-coordinate identities for an arbitrary number of views.
The geometric construction of a basis for the common plane intersection
is in Section 2. The identities apply separately to each free coordinate. -/
noncomputable section
namespace Track
open Finset
variable {I : Type*} [Fintype I]

def energy (w p : I → ℝ) (x : ℝ) := ∑ i, w i * (x-p i)^2

theorem weighted_split (w p : I → ℝ) (x μ : ℝ)
    (hm : ∑ i, w i * (μ-p i) = 0) :
    energy w p x = energy w p μ + (∑ i, w i) * (x-μ)^2 := by
  calc
    _ = ∑ i, (w i * (μ-p i)^2 + w i * (x-μ)^2 +
                2 * (x-μ) * (w i * (μ-p i))) := by
        unfold energy
        apply sum_congr rfl
        intro i _
        ring
    _ = _ := by
        unfold energy
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hm]
        ring

theorem mean_balance (w p : I → ℝ) (h : (∑ i, w i) ≠ 0) :
    (∑ i, w i * ((∑ j, w j * p j)/(∑ j, w j) - p i)) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, mul_div_cancel₀ _ h, sub_self]

theorem weighted_min (w p : I → ℝ) (x μ : ℝ)
    (h : 0 < ∑ i, w i) (hm : ∑ i, w i * (μ-p i) = 0) :
    energy w p μ ≤ energy w p x := by
  rw [weighted_split w p x μ hm]
  exact le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))

theorem free_unique (w p : I → ℝ) (x μ : ℝ)
    (h : 0 < ∑ i, w i) (hm : ∑ i, w i * (μ-p i) = 0)
    (he : energy w p x = energy w p μ) : x = μ := by
  rw [weighted_split w p x μ hm] at he
  by_contra hn
  have hp := mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith

theorem depth_identity {d z u y : ℝ} (hz : z ≠ 0) (h : d = z*u) :
    (u-y)^2 = (1/z^2)*(d-z*y)^2 := by
  rw [h]
  field_simp

theorem plane_row {n x y z s : I → ℝ} {t : ℝ}
    (hr : t = ∑ i, n i * s i) (h : ∀ i, x i - y i = z i)
    (hs : ∀ i, s i = z i + y i) :
    (∑ i, n i * x i) = t := by
  rw [hr]
  apply sum_congr rfl
  intro i _
  rw [hs i, ← h i, sub_add_cancel]

theorem first_harmonic (s t g : I → ℝ) (M F R : ℝ)
    (hs : ∑ i, s i ^ 2 = R) (ht : ∑ i, t i ^ 2 = R) :
    F + (∑ i, g i * (t i - s i)) + M * (∑ i, (t i - s i)^2) =
    (F - (∑ i, g i * s i) + 2*M*R) + ∑ i, (g i - 2*M*s i)*t i := by
  have hd : ∑ i, (t i - s i)^2 =
      (∑ i, t i ^ 2) + (∑ i, s i ^ 2) - 2 * (∑ i, s i * t i) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hd, hs, ht]
  simp_rw [mul_sub, sub_mul, mul_assoc (2*M), sum_sub_distrib]
  rw [← mul_sum]
  ring

end Track
