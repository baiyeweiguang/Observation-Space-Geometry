import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace OSGTrack
open Finset
noncomputable section

-- Each adjacent pair shares a separate point, so its minimized energy
-- is bounded by the cost of the two measured views at the common point.
theorem pairBudget (n : ℕ) (view pair : ℕ → ℝ)
    (hv : ∀ i, 0 ≤ view i)
    (hp : ∀ i < n, pair i ≤ view i + view (i+1)) :
    (∑ i ∈ range n, pair i) ≤ 2 * (∑ i ∈ range (n+1), view i) := by
  have a : (∑ i ∈ range n, pair i) ≤ ∑ i ∈ range n, (view i + view (i+1)) :=
    sum_le_sum fun i hi => hp i (mem_range.mp hi)
  rw [sum_add_distrib] at a
  have b := sum_range_succ' view n
  have c := sum_range_succ view n
  linarith [hv 0, hv n]

-- Coordinatewise Cauchy upper estimate for the track response.
theorem sumSquare {ι : Type} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i)^2 := by
  have a : ∀ i ∈ s, ∑ j ∈ s, 2*x i*x j ≤ ∑ j ∈ s, ((x i)^2 + (x j)^2) := by
    intro i _
    exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (x i-x j)]
  have h := sum_le_sum a
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at h
  nlinarith

-- Exact dual elimination for any finite Euclidean space, expressed
-- via feasibility, a linear pairing and nonnegative squared errors.
theorem dualIdentity (primal dual pairing gap : ℝ)
    (h : gap = primal - 2 * pairing + dual) (p : pairing = dual)
    (hg : 0 ≤ gap) : dual ≤ primal ∧ (dual = primal ↔ gap = 0) := by
  constructor
  · linarith
  · constructor <;> intro <;> linarith

-- Conditional energy enclosure for a sum of point-eliminated terms.
theorem spectralSum {ι : Type} (s : Finset ι) (lo cost hi : ι → ℝ)
    (h : ∀ i ∈ s, lo i ≤ cost i ∧ cost i ≤ hi i) :
    (∑ i ∈ s, lo i) ≤ ∑ i ∈ s, cost i ∧ (∑ i ∈ s, cost i) ≤ ∑ i ∈ s, hi i :=
  ⟨sum_le_sum fun i hi => (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩

-- If the quadratic increment is at least a times the squared norm,
-- and R bounds the dual norm of the residual, the possible gain is bounded.
theorem gapBound (a r t gain : ℝ) (ha : 0 < a)
    (h : gain ≤ 2*r*t - a*t^2) : gain ≤ r^2 / a := by
  rw [le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_right h ha.le, sq_nonneg (r-a*t)]

-- Exact cancellation of the rigid exterior.
theorem exterior {ι : Type} (s : Finset ι) (active : ι → Prop)
    [DecidablePred active] (f g : ι → ℝ)
    (h : ∀ i ∈ s, ¬active i → g i = f i) :
    (∑ i ∈ s, g i) - (∑ i ∈ s, f i) =
    ∑ i ∈ s.filter active, (g i - f i) := by
  rw [← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases ha : active i
  · simp [ha]
  · simp [ha,h i hi ha]

end
end OSGTrack
#print axioms OSGTrack.pairBudget
#print axioms OSGTrack.sumSquare
#print axioms OSGTrack.dualIdentity
#print axioms OSGTrack.spectralSum
#print axioms OSGTrack.gapBound
#print axioms OSGTrack.exterior

namespace OSGTrack
-- Exact finite-step criterion, with E = squared residual norm and
-- E' at zero = -2*m. No Taylor remainder is discarded.
theorem correctionCriterion (a b m t rho : ℝ) (hm : 0 < m) (ht : 0 < t)
    (eq : b - a + 2*t*m = rho*t^2*m) :
    b < a ↔ t*rho < 2 := by
  have h : b - a = (t*rho-2)*(t*m) := by
    rw [show b-a = rho*t^2*m-2*t*m by linarith]
    ring
  have pos : 0 < t*m := mul_pos ht hm
  constructor
  · intro hba
    apply lt_of_not_ge
    intro bad
    have hh := mul_nonneg (sub_nonneg.mpr bad) pos.le
    linarith
  · intro hlt
    have hh := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) pos
    linarith

-- For a feasible change of dual prices, the dual improvement gap
-- equals the weighted size of the correction when the pairing vanishes.
theorem priceGap (primal signal penergy corr cross : ℝ)
    (stationary : signal = penergy + cross)
    (represent : primal = penergy) :
    primal - (2*signal - (penergy+2*cross+corr)) = corr := by
  linarith
end OSGTrack
#print axioms OSGTrack.correctionCriterion
#print axioms OSGTrack.priceGap
