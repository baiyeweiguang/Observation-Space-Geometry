import Regional.Moments

/-! Two-sided second moment brackets with optional sign certification. -/
noncomputable section
namespace Regional
open Finset
variable {I : Type*} [Fintype I]

theorem pos_split (x : ℝ) : (max x 0)^2 + (max (-x) 0)^2 = x^2 := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -x)]
    ring
  rw [max_eq_left h,max_eq_right (by linarith : -x ≤ 0)]
  ring

theorem positive_jensen (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i=1) :
    (max (∑ i, w i*x i) 0)^2 ≤ ∑ i, w i*(max (x i) 0)^2 := by
  have h := w_cauchy w (fun _ => 1) (fun i => max (x i) 0) hw
  simp only [one_pow,mul_one,h1,one_mul] at h
  have hu : max (∑ i, w i*x i) 0 ≤ ∑ i, w i*max (x i) 0 := by
    apply max_le
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)
  apply le_trans _ h
  rw [sq,sq]
  exact mul_self_le_mul_self (le_max_right _ _) hu

theorem hinge_bracket (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i=1) :
    (max (∑ i, w i*x i) 0)^2 ≤ (∑ i, w i*(max (x i) 0)^2) ∧
    (∑ i, w i*(max (x i) 0)^2) ≤
       (∑ i, w i*(x i)^2)-(max (-(∑ i, w i*x i)) 0)^2 := by
  refine ⟨positive_jensen w x hw h1,?_⟩
  have h := positive_jensen w (fun i => -x i) hw h1
  simp only [mul_neg,sum_neg_distrib] at h
  rw [le_sub_iff_add_le]
  apply le_trans (add_le_add (le_refl _) h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add, pos_split]

theorem hinge_width (a b m d : ℝ) :
    (a-(max m 0)^2/d)-(a-(b-(max (-m) 0)^2)/d) = (b-m^2)/d := by
  have h := pos_split m
  rw [← h]
  ring

theorem hinge_one_side (w x : I → ℝ) (h : ∀ i, 0 ≤ x i) :
    ∑ i, w i*(max (x i) 0)^2 = ∑ i, w i*(x i)^2 := by
  apply sum_congr rfl
  intro i _
  rw [max_eq_left (h i)]

theorem hinge_other_side (w x : I → ℝ) (h : ∀ i, x i ≤ 0) :
    ∑ i, w i*(max (x i) 0)^2 = 0 := by
  apply sum_eq_zero
  intro i _
  rw [max_eq_right (h i)]
  ring

end Regional
