import Resolver.Core
namespace Resolver

theorem normalize_residual {d n P : ℝ} (hd : d ≠ 0) :
    (n/d-P)^2 = (n-P*d)^2/d^2 := by
  field_simp

theorem series_residual {s q b x u : ℝ} (h : s*x=b) (e : q=x-u) :
    b-s*u = s*q := by rw [e]; linarith

theorem truncation {z beta : ℝ} (hz : |z| ≤ beta)
    (n : ℕ) : |z^n| ≤ beta^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hz (le_refl beta)) n

theorem contraction {z y a e q r : ℝ} (hq : 0 ≤ q)
    (h : |z-y| ≤ q* |a-y|+e) (ha : |a-y| ≤ r) :
    |z-y| ≤ q*r+e := by
  linarith [mul_le_mul_of_nonneg_left ha hq]

theorem tail_remainder (h m j : ℕ) {beta : ℝ} (hb : 0 ≤ beta) (ht : beta < 1)
    (hm : j ≤ m) (u : ℕ → ℝ) (hu : ∀ n, |u (n+1)| ≤ beta* |u n|) :
    |u (m+h)| ≤ beta^h * |u j| := by
  have bound (a b : ℕ) : |u (a+b)| ≤ beta^b * |u a| := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc,pow_succ']
      exact (hu _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hb)
  have hj := bound j (m-j)
  rw [Nat.add_sub_of_le hm] at hj
  have b := hj.trans (mul_le_mul_of_nonneg_right (pow_le_one₀ hb ht.le) (abs_nonneg _))
  rw [one_mul] at b
  exact (bound m h).trans (mul_le_mul_of_nonneg_left b (pow_nonneg hb _))

theorem rational_test {c p d M : ℝ} (h : |d| < 1) (he : |c*(1+d)-p| ≤ M) :
    |c-p/(1+d)| ≤ M/(1-|d|) := by
  have hn := (abs_lt.mp h).1
  have hd : 0 < 1+d := by linarith
  have hm : 0 ≤ M := (abs_nonneg _).trans he
  rw [show c-p/(1+d) = (c*(1+d)-p)/(1+d) by field_simp,abs_div,abs_of_pos hd]
  exact div_le_div₀ hm he (by linarith) (by linarith [neg_le_abs d])

theorem feasible_gap {L U optimum F : ℝ} (lo : L ≤ optimum) (ok : optimum ≤ F)
    (hi : F ≤ U) : 0 ≤ F-optimum ∧ F-optimum ≤ U-L := by constructor <;> linarith

end Resolver
