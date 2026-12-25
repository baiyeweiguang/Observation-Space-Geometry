import DualBA.Contact
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

namespace DualBA
noncomputable section
open Polynomial

theorem cannot_divide (p : ℝ[X]) : (X^2+C 1)*p ≠ -X := by
  intro e
  have g : (-X : ℝ[X]) ≠ 0 := neg_ne_zero.mpr X_ne_zero
  have t : (X^2+C 1)*p ≠ 0 := by rw [e]; exact g
  have d := congrArg Polynomial.natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul t) (right_ne_zero_of_mul t),
      natDegree_X_pow_add_C, natDegree_neg, natDegree_X] at d
  omega

theorem interval_obstruction {b : ℝ} (hb : 0 < b) (p : ℝ[X]) :
    ¬ ∀ t ∈ Set.Icc (-b) b, (1+t^2)*p.eval t = -t := by
  intro e
  apply cannot_divide p
  apply eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show -b < b by linarith)).mono
  intro t ht
  change eval t ((X^2+C 1)*p) = eval t (-X)
  rw [eval_mul,eval_add,eval_pow,eval_X,eval_C,eval_neg,eval_X,add_comm]
  exact e t ht

theorem flat_no_exact {b : ℝ} (hb : 0 < b) (p : ℝ[X]) {l r : ℝ} (e : l+r=1)
    (hl : ∀ t ∈ Set.Icc (-b) b, l ≤ pair 1 1 t - p.eval t)
    (hr : ∀ t ∈ Set.Icc (-b) b, r ≤ pair 1 (-1) t + p.eval t) : False := by
  apply interval_obstruction hb (p+C (l-1/2))
  intro t ht
  have w := price_normalize e (hl t ht) (hr t ht)
  rw [eval_add,eval_C,← add_sub_assoc]
  exact flat_forced w.1 w.2

theorem strict_for_each_price {b : ℝ} (hb : 0 < b) (p : ℝ[X]) {l r : ℝ}
    (hl : ∀ t ∈ Set.Icc (-b) b, l ≤ pair 1 1 t - p.eval t)
    (hr : ∀ t ∈ Set.Icc (-b) b, r ≤ pair 1 (-1) t + p.eval t) : l+r < 1 := by
  have hx : (0:ℝ) ∈ Set.Icc (-b) b := ⟨by linarith, hb.le⟩
  have s := pair_sum 1 0
  norm_num at s
  exact lt_of_le_of_ne (by linarith [hl 0 hx, hr 0 hx]) (fun e => flat_no_exact hb p e hl hr)

end
end DualBA
