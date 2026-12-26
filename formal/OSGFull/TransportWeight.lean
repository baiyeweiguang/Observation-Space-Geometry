import OSGFull.Parallel
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory Filter Set Metric Function
open scoped NNReal Interval Topology
namespace OSG.Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b c : ℝ}

def weight (a b c t : ℝ) := Real.exp ((if a ≤ b then 2*c else -(2*c)) * (t-a))

theorem weight_pos (a b c t : ℝ) : 0 < weight a b c t := Real.exp_pos _

theorem weight_cont (a b c : ℝ) : Continuous (weight a b c) := by
  unfold weight
  fun_prop

theorem weight_deriv (a b c t : ℝ) :
    HasDerivAt (weight a b c) ((if a ≤ b then 2*c else -(2*c))*weight a b c t) t := by
  let mass := if a ≤ b then 2*c else -(2*c)
  convert (((hasDerivAt_id' t).sub_const a).const_mul mass).exp using 1
  change mass * weight a b c t = weight a b c t * (mass * 1)
  ring

omit [CompleteSpace E] in
theorem integral_bound {D t : ℝ} (ht : t ∈ uIcc a b) (hd : 0 ≤ D)
    (f : ℝ → E) (hf : ∀ r, ‖f r‖ ≤ weight a b c r * (c * D)) :
    ‖∫ r in a..t, f r‖ ≤ weight a b c t * (D / 2) := by
  have hb {u v : ℝ} (h : u ≤ v) :
      ‖∫ r in u..v, f r‖ ≤ ∫ r in u..v, weight a b c r * (c * D) :=
    intervalIntegral.norm_integral_le_of_norm_le h
      (Eventually.of_forall fun r _ => hf r)
      (((weight_cont a b c).mul continuous_const).intervalIntegrable u v)
  have h0 := mul_nonneg (weight_pos a b c a).le (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  rcases le_or_gt a b with h|h
  · rw [uIcc_of_le h] at ht
    have e : ∀ r, HasDerivAt (fun r => weight a b c r * (D/2)) (weight a b c r * (c*D)) r := by
      intro r
      convert (weight_deriv a b c r).mul_const (D/2) using 1
      rw [if_pos h]
      ring
    refine (hb ht.1).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => e r)
      (((weight_cont a b c).mul continuous_const).intervalIntegrable _ _)]
    exact sub_le_self _ h0
  · rw [uIcc_of_ge h.le] at ht
    have e : ∀ r, HasDerivAt (fun r => -(weight a b c r * (D/2))) (weight a b c r * (c*D)) r := by
      intro r
      convert ((weight_deriv a b c r).mul_const (D/2)).neg using 1
      rw [if_neg h.not_ge]
      ring
    rw [intervalIntegral.integral_symm,norm_neg]
    refine (hb ht.2).trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => e r)
      (((weight_cont a b c).mul continuous_const).intervalIntegrable _ _)]
    linarith

end OSG.Transport
