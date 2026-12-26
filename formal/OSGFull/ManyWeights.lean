import OSGFull.ManyCamera
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many
variable {I : Type} [Fintype I]

def W (w : I → ℝ) := ∑ i, w i
def mean (w : I → ℝ) (p : I → V3) := (W w)⁻¹ • (∑ i, w i • p i)
def norm2 (x : V3) := x ⬝ᵥ x

theorem mean_sum (w : I → ℝ) (p : I → V3) (h : W w ≠ 0) :
    ∑ i, w i • (mean w p - p i) = 0 := by
  simp only [smul_sub,sum_sub_distrib,← sum_smul,mean]
  change W w • ((W w)⁻¹ • _) - _ = _
  rw [smul_inv_smul₀ h,sub_self]

theorem offset_sum (w : I → ℝ) (p : I → V3) (x : V3) (h : W w ≠ 0) :
    ∑ i, w i • (x-p i) = W w • (x-mean w p) := by
  simp only [smul_sub,sum_sub_distrib,← sum_smul,mean,W] at *
  rw [smul_inv_smul₀ h]

theorem exact_gap (w : I → ℝ) (p : I → V3) (x y : V3) (h : W w ≠ 0)
    (ho : (x-mean w p) ⬝ᵥ (y-x) = 0) :
    energy w p y = energy w p x + W w * norm2 (y-x) := by
  have he := congrArg (fun z => z ⬝ᵥ (y-x)) (offset_sum w p x h)
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,ho,mul_zero] at he
  have hx (i) : w i * ((y-p i) ⬝ᵥ (y-p i)) =
      w i * ((x-p i) ⬝ᵥ (x-p i)) + w i * norm2 (y-x) +
      2 * (w i * ((x-p i) ⬝ᵥ (y-x))) := by
    rw [show y-p i = x-p i + (y-x) by abel,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (y-x) (x-p i),norm2]
    ring
  simp only [energy,hx,sum_add_distrib,← mul_sum,he,mul_zero,add_zero,← sum_mul,W]

theorem norm_zero (x : V3) : 0 ≤ norm2 x ∧ (norm2 x = 0 ↔ x = 0) :=
  ⟨sum_nonneg (s := univ) fun i _ => mul_self_nonneg (x i),dotProduct_self_eq_zero⟩

variable [LinearOrder I]
def pairs (f : I → I → ℝ) := ∑ i, ∑ j, if i < j then f i j else 0
theorem double_sum (f : I → I → ℝ) (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2*pairs f = ∑ i, ∑ j, f i j := by
  let h := fun i j => if i<j then f i j else 0
  change 2 * (∑ i, ∑ j, h i j) = _
  rw [two_mul,sum_comm (f := h)]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with a|a|a
  · simp [h,a,not_lt_of_ge a.le]
  · subst j; simp [h,hz]
  · simp [h,a,not_lt_of_ge a.le,hs i j]

theorem variance (w : I → ℝ) (t : I → V3)
    (h : ∑ i, w i • t i = 0) :
    pairs (fun i j => w i*w j*norm2 (t i-t j)) = W w * ∑ i, w i * norm2 (t i) := by
  let f := fun i j => w i*w j*norm2 (t i-t j)
  have hs (i j) : f i j = f j i := by
    simp only [f,norm2,show t j - t i = -(t i-t j) by abel,neg_dotProduct,dotProduct_neg,neg_neg]
    ring
  have hz (i) : f i i = 0 := by simp [f,norm2]
  have hv (i : I) : ∑ j, w j * (t i ⬝ᵥ t j) = 0 := by
    simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using
      congrArg (fun v => t i ⬝ᵥ v) h
  have hh (i j) : f i j =
      (w i * norm2 (t i))*w j + w i*(w j*norm2 (t j)) - (2*w i)*(w j*(t i ⬝ᵥ t j)) := by
    simp only [f,norm2,sub_dotProduct,dotProduct_sub,dotProduct_comm (t j) (t i)]
    ring
  have he := double_sum f hs hz
  simp only [hh,sum_sub_distrib,sum_add_distrib,← mul_sum,hv,mul_zero,sub_zero,← sum_mul] at he
  change pairs f = _
  unfold W
  linarith only [he]
end OSG.Many
