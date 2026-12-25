import DualBA.Core

namespace DualBA
noncomputable section

theorem perturb {k u v p q l a b : ℝ} (base : l ≤ k+u-v)
    (hu : |p-u| ≤ a) (hv : |q-v| ≤ b) :
    l-a-b ≤ k+p-q := by
  linarith [(abs_le.mp hu).1,(abs_le.mp hv).2]

theorem retain_growth {F star d mass alpha mu : ℝ} (base : alpha*d ≤ F-star)
    (h : mass ≤ 2*d) (hm : 0 ≤ mu) :
    (alpha-2*mu)*d ≤ (F-mu*mass)-star := by
  linarith [mul_le_mul_of_nonneg_left h hm]

theorem jet_error {jet d r q e : ℝ} (hd : 0 ≤ d) (hq : |q-r| ≤ e) :
    |(jet+d*q)-(jet+d*r)| ≤ e*d := by
  rw [show jet+d*q-(jet+d*r) = (q-r)*d by ring, abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right hq hd

theorem absorb {k u v p q l a b c mu : ℝ}
    (base : l ≤ k-mu*(a+b+c)+u-v)
    (hu : |p-u| ≤ mu*a) (hv : |q-v| ≤ mu*b) (hm : 0 ≤ mu) (hc : 0 ≤ c) :
    l+mu*c ≤ k+p-q ∧ l ≤ k+p-q := by
  have h := perturb base hu hv
  constructor <;> linarith [mul_nonneg hm hc]

theorem zero_contact {p u mu : ℝ} (h : |p-u| ≤ mu*0) : p = u := by
  rw [mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem assembled_certificate {n : ℕ} (f l p : ℕ → ℝ) (h0 : p 0 = 0) (hn : p n = 0)
    (v a c : ℕ → ℝ) (mu : ℝ) (hm : 0 ≤ mu)
    (hc : ∀ i < n, 0 ≤ c i)
    (err : ∀ i, |p i-v i| ≤ mu*a i)
    (h : ∀ i < n, l i ≤ f i - mu*(a i+a (i+1)+c i)+v i-v (i+1)) :
    ∑ i ∈ Finset.range n, l i ≤ ∑ i ∈ Finset.range n, f i :=
  weak f l p h0 hn (fun i hi => (absorb (h i hi) (err i) (err (i+1)) hm (hc i hi)).2)

theorem riccati {A B C x y : ℝ} (ha : A ≠ 0) :
    A*x^2 + 2*B*x*y + C*y^2 =
    A*(x+B*y/A)^2 + (C-B^2/A)*y^2 := by
  field_simp
  ring

theorem riccati_floor {A B C x y : ℝ} (ha : 0 < A) :
    0 ≤ A*x^2 + 2*B*x*y + C*y^2 - (C-B^2/A)*y^2 := by
  rw [riccati ha.ne', add_sub_cancel_right]
  positivity

end
end DualBA
