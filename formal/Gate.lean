import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
OSG frozen correction. Scalar implications of the model assumptions.
These statements do not assert the model assumptions for a given image graph.
-/
namespace OSGGate
noncomputable section

-- Conditional quadratic minorant along any one comparison displacement.
-- E uses the sum of squares and g is its half-gradient.
theorem comparison (cost target a radius mu : ℝ) (hm : 0 < mu)
    (h : cost - target ≤ 2*a*radius - mu*radius^2) :
    cost - target ≤ a^2 / mu := by
  apply (le_div_iff₀ hm).2
  nlinarith [mul_le_mul_of_nonneg_right h hm.le, sq_nonneg (a - mu*radius)]

-- A PCG residual evaluated against its own exact inverse direction.
-- b is the norm of that direction in M, e is the residual dual norm in H.
theorem residual (b e u lam : ℝ) (hl : 0 < lam) (hb : 0 ≤ b)
    (h1 : lam*b^2 ≤ e^2) (h2 : e^2 ≤ u*b) : e^2 ≤ u^2 / lam := by
  apply (le_div_iff₀ hl).2
  by_cases hz : b = 0
  · rw [hz] at h2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show e^2 ≤ 0 by linarith) hl.le, sq_nonneg u]
  have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
  have q : b*lam ≤ u := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith
  have hu : 0 ≤ u := le_trans (by positivity) q
  nlinarith [mul_le_mul_of_nonneg_right h2 hl.le, mul_le_mul_of_nonneg_right q hu]

-- Orthogonality of the correction and the preconditioned solve error
-- eliminates the cross term in the old dual gradient norm.
theorem split (a m e cross : ℝ)
    (h : a^2 = m + 2*cross + e^2) (hz : cross = 0) :
    a^2 = m + e^2 := by linarith

-- Combine two distinct comparisons to the same candidate.
theorem envelope (old new target a b s err eta mu r t : ℝ)
    (hm : 0 < mu) (hb : 0 ≤ b) (ha : a^2 ≤ s^2 + err^2)
    (hd : b ≤ eta*s + err)
    (h0 : old - target ≤ 2*a*r - mu*r^2)
    (h1 : new - target ≤ 2*b*t - mu*t^2) :
    new - target ≤ min ((s^2 + err^2)/mu - (old-new)) ((eta*s + err)^2/mu) := by
  apply le_min
  · have h := comparison old target a r mu hm h0
    have h' := div_le_div_of_nonneg_right ha hm.le
    linarith
  · apply le_trans (comparison new target b t mu hm h1)
    apply div_le_div_of_nonneg_right _ hm.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ eta*s + err + b by linarith)]

-- Use eps/(1+eps) if the intended comparison is relative to the target.
theorem relativeStop (new target bound eps : ℝ) (he : 0 ≤ eps)
    (h : new - target ≤ bound) (ht : bound ≤ eps * new / (1+eps)) :
    new ≤ (1+eps)*target := by
  have hh := (le_div_iff₀ (show 0 < 1+eps by linarith)).mp (h.trans ht)
  nlinarith

-- Omitting the camera self blocks uses the zero row sums only.
theorem crossing (suffix leftPart opposite : ℝ)
    (h : suffix = leftPart + opposite) (gauge : suffix = 0) :
    opposite = -leftPart := by linarith

end
end OSGGate
