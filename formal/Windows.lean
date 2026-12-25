import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace OSGWindows
open Finset
noncomputable section

-- Per-incidence rational remainder after stereo lifting.
theorem disparity (D b u : ℝ) (h : D - 1 = D*b) :
    2*D*u = 2*u + D*(2*b*u) := by
  nlinarith [congrArg (fun x : ℝ => 2*x*u) h]

-- Bound an uncertain rational mixed term by two squares.
theorem mixed (x y t d : ℝ) (lo : -d ≤ t) (hi : t ≤ d) :
    -(d*(x^2+y^2)) ≤ 2*t*x*y := by
  have h1 := mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (x-y))
  have h2 := mul_nonneg (show 0 ≤ d+t by linarith) (sq_nonneg (x+y))
  linarith

theorem chord (r a h : ℝ) (hh : h < 1)
    (hr : r ≤ h*(a+r)) : r ≤ h/(1-h)*a := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 1-h by linarith)).2
  linarith

-- Perturbation of the moment term and a sufficient margin.
theorem margin (value model b h s a w : ℝ) (sh : 0 ≤ s*h)
    (change : value ≥ model - b*(2*h+h^2)*a^2 - 2*s*h*a*w)
    (test : model ≥ (b*(2*h+h^2)+s*h)*a^2 + s*h*w^2) :
    0 ≤ value := by
  linarith [mul_nonneg sh (sq_nonneg (a-w))]

-- A certificate on disjoint pieces remains valid after restoring
-- compatibility constraints. Specialization to a consistent assignment.
theorem localSum {ι : Type} (s : Finset ι) (piece : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ piece i) : 0 ≤ ∑ i ∈ s, piece i :=
  sum_nonneg h

-- Full finite-change conclusion. The matrix sufficient tests above
-- enter through the nonnegative aggregate C.
theorem finalGap (cost trial pair gapNorm t mu C : ℝ) (hm : 0 < mu)
    (expand : trial - cost = 2*pair + mu*t^2 + C)
    (hC : 0 ≤ C) (cs : -gapNorm*t ≤ pair) :
    cost - trial ≤ gapNorm^2 / mu := by
  apply (le_div_iff₀ hm).2
  have h : cost - trial ≤ 2*gapNorm*t-mu*t^2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h hm.le, sq_nonneg (gapNorm - mu*t)]

end
end OSGWindows
