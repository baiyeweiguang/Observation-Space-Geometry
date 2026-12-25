import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace OSGStress
open Finset
noncomputable section

-- The pairing equality comes from the edge equilibrium equations.
-- In whitened observation coordinates the gap is exactly this square.
theorem gap {ι : Type} (S : Finset ι) (x y : ι → ℝ) (b : ℝ)
    (heq : ∑ i ∈ S, x i * y i = b) :
    (∑ i ∈ S, x i ^ 2) - (2*b - ∑ i ∈ S, y i ^ 2) =
      ∑ i ∈ S, (x i - y i)^2 := by
  rw [← heq, mul_sum]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc]
  ring

-- Conditional optimal scaling along any non-null motion.
theorem scale (b E a : ℝ) (h : 0 < E) :
    2*a*b - E*a^2 ≤ b^2/E := by
  apply (le_div_iff₀ h).2
  nlinarith [sq_nonneg (E*a-b)]

-- Exact line minimization in a feasible color block is monotone.
theorem colorDescent (old new change : ℝ)
    (h : old = new + change^2) : new ≤ old := by nlinarith [sq_nonneg change]

-- After each half sweep the energy splits into a constrained minimum
-- and a positive squared displacement.
theorem sweep (before mid after a b : ℝ)
    (he : before = mid + a^2) (ho : mid = after + b^2) :
    after ≤ before ∧ before - after = a^2 + b^2 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

-- One scalar component of the exact rational stereo lift.
theorem lift (n y z : ℝ) (hz : 1+z ≠ 0) :
    n*y = n*y/(1+z) + z*(n*y)/(1+z) := by field_simp

-- Nonlinear comparison. E = ||r||², E' = ||r + change||².
-- The stress n has dual pairing p with the actual observation change.
-- q is the pairing of r-n with that change.
theorem finiteStep (E E' p q t a k : ℝ) (hk : k < 1)
    (expand : E' = E + 2*(p+q) + t^2)
    (stress : -k*t^2 ≤ 2*p) (cs : -a*t ≤ q) :
    E - E' ≤ a^2/(1-k) := by
  have h : 0 < 1-k := by linarith
  have hi : E - E' ≤ 2*a*t - (1-k)*t^2 := by linarith
  apply (le_div_iff₀ h).2
  nlinarith [mul_le_mul_of_nonneg_right hi h.le, sq_nonneg (a-(1-k)*t)]


-- For a symmetric matrix L with L1=0 and LP=stress, these are
-- the three terms of the Gram expansion on the left and right.
theorem congruence (base a b qa qb : ℝ)
    (congr : base + 2*a + qa = base + 2*b + qb) :
    2*(b-a) = qa-qb := by linarith

-- Identity including the rational disparity term and the gap vector.
theorem finiteIdentity (delta norm2 gap normal left right rat : ℝ)
    (h : delta = norm2 + 2*gap + 2*normal)
    (n : 2*normal = left-right + 2*rat) :
    delta = 2*gap + (norm2 + left-right + 2*rat) := by linarith

-- A sufficient scalar test for an entire relative disparity box.
theorem box (q base diff eps rho L w : ℝ)
    (hw : 0 ≤ w) (h0 : base ≥ eps*w)
    (h1 : diff ≥ -(2*rho + rho^2 + rho*L)*w)
    (h2 : q = base + diff) (h3 : eps ≥ 2*rho + rho^2 + rho*L) :
    0 ≤ q := by
  have := mul_le_mul_of_nonneg_right h3 hw
  linarith

end
end OSGStress
