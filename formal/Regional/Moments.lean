import Regional.Core

/-! Mass, first moment and scalar second moment in fixed cells. -/
noncomputable section
namespace Regional
open Finset

variable {I : Type*} [Fintype I]

theorem capped_difference {a b B d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ B) (h2 : b ≤ B) (hd : |a-b| ≤ d) :
    |a^2-b^2| ≤ 2*B*d := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  exact mul_le_mul (by linarith : a+b ≤ 2*B) hd (abs_nonneg _) (by linarith)

theorem cap_distance {a b d B : ℝ} (hd : 0 ≤ d) (h : a ≤ b+d) :
    min B a ≤ min B b + d := by
  rcases le_total B b with g|g
  · rw [min_eq_left g]
    exact (min_le_left B a).trans (by linarith)
  rw [min_eq_right g]
  exact (min_le_right B a).trans h

theorem center_shift (w x : I → ℝ) (c z : ℝ)
    (h : ∑ i, w i*(x i-c) = 0) :
    (∑ i, w i*(x i-z)^2) =
     (∑ i, w i*(x i-c)^2) + (∑ i, w i)*(c-z)^2 := by
  have id (i : I) : w i*(x i-z)^2 =
      w i*(x i-c)^2 + w i*(c-z)^2 + w i*(x i-c)*(2*(c-z)) := by ring
  simp_rw [id]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,h,zero_mul,add_zero]

theorem centered_from_moment (w x : I → ℝ) (c : ℝ)
    (h : ∑ i, w i*x i = (∑ i, w i)*c) :
    ∑ i, w i*(x i-c) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul,h,sub_self]

theorem energy (w x : I → ℝ) (c : ℝ) (h : ∑ i, w i*(x i-c) = 0) :
    (∑ i, w i*(x i-c)^2) = (∑ i, w i*(x i)^2) - (∑ i, w i)*c^2 := by
  have hh := center_shift w x c 0 h
  simp only [sub_zero] at hh
  linarith

theorem moment_merge {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*x^2+b*y^2-(a*x+b*y)^2/(a+b) = a*b/(a+b)*(x-y)^2 := by
  have : 0 < a+b := by linarith
  field_simp
  ring

theorem variance_vs_fixed (w x : I → ℝ) (c z : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i*(x i-c) = 0) :
    (∑ i, w i*(x i-c)^2) ≤ ∑ i, w i*(x i-z)^2 := by
  rw [center_shift w x c z h]
  exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun i _ => hw i) (sq_nonneg _))

theorem w_cauchy (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i*a i*b i)^2 ≤ (∑ i, w i*(a i)^2)*(∑ i, w i*(b i)^2) := by
  let f (i j : I) := w i*w j*(a i*b j-a j*b i)^2
  have p : 0 ≤ ∑ i, ∑ j, f i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  have id (i j : I) : f i j =
    (w i*(a i)^2)*(w j*(b j)^2) + (w i*(b i)^2)*(w j*(a j)^2)
      - 2 * ((w i*a i*b i)*(w j*a j*b j)) := by unfold f; ring
  simp_rw [id,sum_sub_distrib,sum_add_distrib,← mul_sum, ← sum_mul] at p
  nlinarith only [p]

theorem rms_sum (w a b d : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i, b i ≤ a i+d i)
    {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (sa : ∑ i, w i*(a i)^2=A^2) (sd : ∑ i, w i*(d i)^2=D^2) :
    (∑ i, w i*(b i)^2) ≤ (A+D)^2 := by
  have c := w_cauchy w a d hw
  rw [sa,sd, ← mul_pow] at c
  have ca : (∑ i, w i*a i*d i) ≤ A*D := by
    by_contra! h'
    nlinarith only [c,mul_nonneg ha hd,h']
  calc
    _ ≤ ∑ i, w i * (a i+d i)^2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [sq,sq]
      exact mul_self_le_mul_self (hb i) (h i)
    _ = (∑ i, w i*(a i)^2) + (∑ i, w i*(d i)^2) + 2*(∑ i, w i*a i*d i) := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by rw [sa,sd]; linarith

theorem rms_to_absolute {a b d : ℝ} (hb : 0 ≤ b) (hu : b ≤ a+d) :
    b^2 ≤ a^2 + 2*a*d+d^2 := by
  have h := mul_self_le_mul_self hb hu
  linarith

theorem certificate {F U L H : ℝ} (hl : L ≤ F) (hu : F ≤ U)
    (h : U-L ≤ H) : |(L+U)/2 - F| ≤ H/2 := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Regional
