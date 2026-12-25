import DualBA.Oracle
namespace DualBA
noncomputable section

theorem monomial_to_linear {x y : ℝ} (h : |y| ≤ 1) : |x*y| ≤ |x| := by
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left h (abs_nonneg x)

theorem diagonal_linear {x : ℝ} (h : |x| ≤ 1) : x^2 ≤ |x| := by
  nlinarith [sq_abs x,abs_nonneg x]

theorem cauchy_piece {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (x s t : ℝ) :
    0 ≤ c*w*s^2-2*c* |x| *s*t+c/w*x^2*t^2 := by
  have hid : c*w*s^2-2*c* |x| *s*t+c/w*x^2*t^2 =
      c/w*(w*s-|x| *t)^2 := by
    field_simp
    linear_combination (-c*t^2) * sq_abs x
  rw [hid]
  exact mul_nonneg (div_nonneg hc hw.le) (sq_nonneg _)

theorem weighted_square {ι : Type*} (s : Finset ι) (c w x : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hw : ∀ i ∈ s, 0 < w i)
    {e : ℝ} (h : |e| ≤ ∑ i ∈ s, c i * |x i|) :
    e^2 ≤ (∑ i ∈ s, c i*w i)*(∑ i ∈ s, c i/w i*(x i)^2) := by
  let A := ∑ i ∈ s, c i*w i
  let B := ∑ i ∈ s, c i* |x i|
  let C := ∑ i ∈ s, c i/w i*(x i)^2
  have ha : 0 ≤ A := Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hw i hi).le
  have he : e^2 ≤ B^2 := by
    have he' : |e| ≤ B := h
    nlinarith [sq_abs e,abs_nonneg e]
  refine he.trans ?_
  by_cases hz : A = 0
  · have hz' : ∀ i ∈ s, c i*w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hc i hi) (hw i hi).le)).mp hz
    have hb : B = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(mul_eq_zero.mp (hz' i hi)).resolve_right (hw i hi).ne',zero_mul]
    change B^2 ≤ A*C
    rw [hz,hb]
    norm_num
  · have hj : 0 ≤ ∑ i ∈ s,
        (c i*w i*B^2-2*(c i* |x i|)*B*A+c i/w i*(x i)^2*A^2) := by
      refine Finset.sum_nonneg fun i hi => ?_
      simpa only [mul_assoc] using cauchy_piece (hc i hi) (hw i hi) (x i) B A
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
        ← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul] at hj
    change 0 ≤ A*B^2-2*B*B*A+C*A^2 at hj
    change B^2 ≤ A*C
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne ha (Ne.symm hz))
    linarith

end
end DualBA
