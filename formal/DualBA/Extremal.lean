import DualBA.Contact
namespace DualBA
noncomputable section
open Finset

theorem ratio_test {a t p r : ℝ} (ht : t ≠ 0) (he : error a t p = t^2*r) :
    (1/2 ≤ pair a 1 t - p ∧ 1/2 ≤ pair a (-1) t + p) ↔ 2* |r| ≤ a^2-1 := by
  rw [contact_iff,he,abs_mul,abs_of_nonneg (sq_nonneg t)]
  unfold width
  have h := sq_pos_of_ne_zero ht
  constructor
  · intro u
    apply le_of_mul_le_mul_left _ h
    linarith
  · intro u
    linarith [mul_le_mul_of_nonneg_left u h.le]

theorem interpolation_bound {ι : Type*} (s : Finset ι) (w v : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, |v i| ≤ c) :
    |∑ i ∈ s, w i*v i| ≤ c*∑ i ∈ s, |w i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem interpolation_attain {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (h : ∀ i ∈ s, w i*v i = |w i|) :
    ∑ i ∈ s, w i*v i = ∑ i ∈ s, |w i| :=
  Finset.sum_congr rfl h

theorem order_necessary {a z H : ℝ} (ha : 0 ≤ a) (hz : |z| = a)
    (h : |z| ≤ ((a^2-1)/2)*H) : 2*a ≤ (a^2-1)*H ∧ 0 ≤ |z| := by
  constructor <;> linarith

theorem order_sufficient {a z H : ℝ} (ha : 0 ≤ a) (hH : 0 < H)
    (hz : |z| ≤ 1) (h : 2*a ≤ (a^2-1)*H) : 2* |a/H*z| ≤ a^2-1 := by
  rw [abs_mul,abs_of_nonneg (div_nonneg ha hH.le)]
  have ht := mul_le_mul_of_nonneg_left hz (div_nonneg ha hH.le)
  have he := (div_le_iff₀ hH).mpr (show a ≤ ((a^2-1)/2)*H by linarith)
  linarith

theorem geometric_coeff {q t b : ℝ} (hq : 1-q ≠ 0)
    (hb : b^2*(1-q)^2 = 4*q) :
    1 + b^2*t^2 = (1+2*q*(2*t^2-1)+q^2)/(1-q)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hq)).mpr
  linear_combination t^2*hb

theorem flat_gap {M x y : ℝ} (h : x = 1/2-M) (g : y = 1/2-M) :
    1-(x+y) = 2*M := by linarith

end
end DualBA
