import Resolver.Core
namespace Resolver
noncomputable section
open Finset

def coeff (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i*g (n-i)

theorem split_last (f g : ℕ → ℝ) (n : ℕ) :
    coeff f g n = (∑ i ∈ range n, f i*g (n-i)) + f n*g 0 := by
  simp [coeff,sum_range_succ]

theorem inverse_step {f g : ℕ → ℝ} {n : ℕ} (hf : f 0 ≠ 0)
    (h : g n = -(∑ i ∈ range n, g i*f (n-i))/(f 0)) : coeff g f n = 0 := by
  rw [split_last, h, div_mul_cancel₀ _ hf, add_neg_cancel]

theorem perturb_coeff {n : ℕ} (f g u v : ℕ → ℝ)
    (a : ∀ i < n, f i = u i) (b : ∀ i < n, g i = v i) (hn : 0 < n) :
    coeff f g n-coeff u v n = (f n-u n)*g 0 + f 0*(g n-v n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [split_last,split_last,Finset.sum_range_succ',Finset.sum_range_succ']
    have hs : (∑ i ∈ range n, f (i+1)*g (n+1-(i+1))) =
        ∑ i ∈ range n, u (i+1)*v (n+1-(i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [a _ (by omega),b _ (by omega)]
    rw [hs,Nat.sub_zero,a 0 hn,b 0 hn]
    ring

theorem geometric_tail {z : ℝ} (n : ℕ) :
    (1-z)*∑ i ∈ range n, z^i = 1-z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem geometric_cap {z : ℝ} (hz : 0 ≤ z) (hl : z < 1) (n : ℕ) :
    ∑ i ∈ range n, z^i ≤ 1/(1-z) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-z)).mpr
  rw [mul_comm,geometric_tail]
  exact sub_le_self _ (pow_nonneg hz n)

theorem local_tail {a z : ℝ} (hz : 0 ≤ z) (hl : z < 1) (ha : 0 ≤ a)
    (k n : ℕ) (u : ℕ → ℝ) (h : ∀ i, |u i| ≤ a*z^(k+1)*z^i) :
    |∑ i ∈ range n,u i| ≤ a*z^(k+1)/(1-z) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [← Finset.mul_sum]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (geometric_cap hz hl n) (mul_nonneg ha (pow_nonneg hz _))

theorem order_cost {u c m B : ℝ} (h : c ≤ (m/2)*u^2) (hm : 0 ≤ m)
    (hu : |u| ≤ B) : c ≤ m*B^2/2 := by
  have e : u^2 ≤ B^2 := by nlinarith [abs_nonneg u,sq_abs u]
  linarith [mul_le_mul_of_nonneg_left e hm]
end
end Resolver
