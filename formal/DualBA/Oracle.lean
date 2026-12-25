import DualBA.Core

namespace DualBA
noncomputable section

theorem screened_floor {F q A U L : ℝ} (hA : -A ≤ q)
    (screen : F ≤ U+A → L ≤ F+q) : min L U ≤ F+q := by
  by_cases h : F ≤ U+A
  · exact (min_le_left _ _).trans (screen h)
  · exact (min_le_right _ _).trans (by linarith)

theorem fallback {F q A : ℝ} (h : 0 ≤ F) (g : -A ≤ q) : -A ≤ F+q := by linarith

theorem inexact_support {D E l u s : ℝ}
    (he : E ≤ u+s) (hl : l ≤ D) : E ≤ D+s+(u-l) := by linarith

theorem square_budget {a b c : ℝ} (hc : 0 ≤ c) (h : a^2+b^2 ≤ c^2) : |a| ≤ c := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b]

theorem weighted_product {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2* |x*y| ≤ v/u*x^2+u/v*y^2 := by
  rw [abs_mul]
  field_simp
  nlinarith [sq_nonneg (v* |x|-u* |y|),sq_abs x,sq_abs y,
    show (v* |x|)^2 = v^2*x^2 by rw [mul_pow,sq_abs],
    show (u* |y|)^2 = u^2*y^2 by rw [mul_pow,sq_abs]]

theorem residual_floor {c l q e d M tau : ℝ} (ht : 0 < tau) (hs : tau ≤ 1)
    (he : |e| ≤ d) (hm : (q+e)^2 ≤ M) :
    c^2 + 2*c*(l+q) + (1-tau)*l^2 - 2* |c| *d - (1/tau-1)*M ≤ (c+l+q+e)^2 := by
  have ha : -(|c| *d) ≤ c*e := by
    apply (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hx : 0 ≤ (1/tau-1) := by rw [sub_nonneg,le_div_iff₀ ht]; linarith
  have hb : 0 ≤ tau*l^2+2*l*(q+e)+(1/tau)*(q+e)^2 := by
    apply nonneg_of_mul_nonneg_left _ ht
    field_simp
    nlinarith [sq_nonneg (tau*l+(q+e))]
  linarith [mul_le_mul_of_nonneg_left hm hx]

theorem loading {x a p b m : ℝ} (h : |x| ≤ 1) (g : a ≤ p) :
    p*x^2+2*(b-m)*x-(p-a)-2* |m| ≤ a*x^2+2*b*x := by
  have ht : x^2 ≤ 1 := by nlinarith [abs_le.mp h]
  have hb : |m*x| ≤ |m| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg m)
  linarith [(abs_le.mp hb).1,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr g)]

theorem profile_floor {x p b c : ℝ} (hp : 0 < p) :
    c-b^2/p ≤ p*x^2+2*b*x+c := by
  field_simp
  nlinarith [sq_nonneg (p*x+b)]

end
end DualBA
