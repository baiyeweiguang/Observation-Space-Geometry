import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Resolver
noncomputable section

theorem complete {A B C t W : ℝ} (ha : A ≠ 0) (hw : W ≠ 0) :
    (A*t^2+2*B*t+C)/W =
      (A*C-B^2)/(W*A)+ A/W*(t+B/A)^2 := by
  field_simp
  ring

theorem profile {A B C t W : ℝ} (ha : 0 < A) (hw : 0 < W) :
    (A*C-B^2)/(W*A) ≤ (A*t^2+2*B*t+C)/W := by
  rw [complete ha.ne' hw.ne']
  exact le_add_of_nonneg_right (by positivity)

theorem attained {A B C W : ℝ} (ha : 0 < A) (hw : 0 < W) :
    (A*(-B/A)^2+2*B*(-B/A)+C)/W=(A*C-B^2)/(W*A) := by
  field_simp
  ring

theorem fiber_unique {A B C t W : ℝ} (ha : 0 < A) (hw : 0 < W)
    (eq : (A*t^2+2*B*t+C)/W=(A*C-B^2)/(W*A)) : t = -B/A := by
  rw [complete ha.ne' hw.ne'] at eq
  have m : (t+B/A)^2=0 :=
    (mul_eq_zero.mp (show A/W*(t+B/A)^2=0 by linarith)).resolve_left (div_pos ha hw).ne'
  have hx : t+B/A=0 := sq_eq_zero_iff.mp m
  rw [neg_div]
  linarith

theorem cleared {a b P A dP dA : ℝ} :
    dP*(a^2*b^2*A)-P*(2*a*b^2*A+a^2*b^2*dA)=
    a*b^2*(a*A*dP-P*(2*A+a*dA)) := by ring

theorem lift_linear {g0 g1 z : ℝ} (h : g1 ≠ 0) (e : g0+g1*z=0) : z = -g0/g1 := by
  apply (eq_div_iff h).mpr
  linarith

theorem lift_depth {l Z X e h : ℝ} (hd : 1-e*l ≠ 0)
    (p : l*(Z+e*h)=X+h) : h=(l*Z-X)/(1-e*l) := by
  apply (eq_div_iff hd).mpr
  linarith

theorem rule_out {L U q : ℝ} (hu : L ≤ U) (hb : U < q^2) (hr : 0 ≤ q)
    {d : ℝ} (hd : d^2 ≤ L) : |d| < q := by
  rw [abs_lt]
  constructor <;> nlinarith

theorem explicit_bracket :
   ((1658938520581253401:ℚ)/250000000000000000000000 -
    6635754082325013603/1000000000000000000000000) = 1/10^24 := by norm_num

end
end Resolver
