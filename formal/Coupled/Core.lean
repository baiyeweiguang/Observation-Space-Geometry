import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite algebra for local coordinates, independent of camera count. -/
noncomputable section
namespace Coupled

def sq2 (a b : ℝ) := a^2+b^2
def sq3 (a b t : ℝ) := a^2+b^2+t^2

theorem transverse (a b t p q : ℝ) :
    sq2 (a-p*t) (b-q*t) ≤ (1+p^2+q^2)*sq3 a b t := by
  unfold sq2 sq3
  linarith only [sq_nonneg (p*a+q*b+t),sq_nonneg (q*a-p*b)]

theorem dot_lower (r s x y : ℝ) :
    0 ≤ sq2 r s + 2*(r*x+s*y) + sq2 x y := by
  unfold sq2
  linarith only [sq_nonneg (x+r),sq_nonneg (y+s)]

theorem scaled_dot (r s x y t : ℝ) :
    -2*t*(r*x+s*y) ≤ sq2 x y + sq2 r s * t^2 := by
  unfold sq2
  linarith only [sq_nonneg (x+t*r),sq_nonneg (y+t*s)]

theorem perspective_change {a t p : ℝ} (h : 0 < 1+t) :
    (p+a)/(1+t) = p + (a-p*t)/(1+t) := by
  field_simp
  ring

theorem square_shift {w : ℝ} (v d x : ℝ) (hw : 0 < w) :
    w*(x-v)^2 + 2*d*(x-v) =
    w*(x-(v-d/w))^2 - d^2/w := by
  field_simp
  ring

end Coupled
