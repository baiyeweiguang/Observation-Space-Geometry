import Profile.Core
import Mathlib.Algebra.Polynomial.Taylor

/-! Algebraic form of the variational 2n+1 rule along any polynomial line. -/
namespace Profile
open Polynomial
variable {R : Type*} [CommRing R]

theorem second_order_line (p : R[X]) (x h : R) :
    ∃ v, p.eval (x+h) = p.eval x + h*(derivative p).eval x + h^2*v := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    use a+b
    rw [map_add,eval_add,eval_add,eval_add,ha,hb]
    ring
  | monomial n a hp =>
    obtain ⟨v,hv⟩ := hp
    let q := C a * (X:R[X])^n
    use (derivative q).eval x+(x+h)*v
    rw [pow_succ,← mul_assoc]
    change (q*X).eval _ = (q*X).eval _ + _*(derivative (q*X)).eval _ + _
    rw [derivative_mul,derivative_X,mul_one,eval_mul (p:=q) (q:=X) (x:=x+h),
        eval_mul (p:=q) (q:=X) (x:=x),eval_add,eval_mul (p:=derivative q) (q:=X),
        eval_X,eval_X,show q.eval (x+h) = _ from hv]
    dsimp [q]
    ring

theorem stationary_jet (p : R[X]) (x y t : R) (n : ℕ)
    (hz : (derivative p).eval x = 0) (h : t^(n+1) ∣ y-x) :
    t^(2*n+2) ∣ p.eval y-p.eval x := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨v,hv⟩ := second_order_line p x (y-x)
  rw [show x+(y-x)=y by ring,hz,hb] at hv
  use b^2*v
  rw [hv,show 2*n+2=(n+1)*2 by omega,pow_mul]
  ring

theorem unchanged_coefficients (p : R[X][X]) (x y : R[X]) (n d : ℕ)
    (hz : (derivative p).eval x = 0) (h : X^(n+1) ∣ y-x) (hd : d ≤ 2*n+1) :
    (p.eval y).coeff d = (p.eval x).coeff d := by
  obtain ⟨v,hv⟩ := stationary_jet p x y X n hz h
  apply sub_eq_zero.mp
  rw [← coeff_sub,hv,coeff_X_pow_mul',if_neg (show ¬2*n+2 ≤ d by omega)]

theorem shifted_center (u : ℝ) (n : ℕ) :
    (1/4:ℝ)^(n+1) ≤ (u^2)^(n+1)+(u-1)^2 := by
  by_cases hu : 1/4 ≤ u^2
  · exact (pow_le_pow_left₀ (by norm_num) hu (n+1)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h : (1/4:ℝ)^(n+1) ≤ (1/4:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h' : u < 1/2 := by nlinarith
  apply h.trans
  have hn : 0 ≤ (u^2)^(n+1) := by positivity
  nlinarith [sq_nonneg (u-1/2)]

end Profile
