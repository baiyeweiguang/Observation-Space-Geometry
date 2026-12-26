import OSGFull.WindowNorm
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I : Type} [Fintype I]

theorem cauchy_abs (x y : V3) : |x ⬝ᵥ y| ≤ len x * len y := by
  rw [abs_le]
  have hh : len (-x) = len x := by simp [len]
  refine ⟨?_,cauchy _ _⟩
  have h := cauchy (-x) y
  rw [neg_dotProduct,hh] at h
  linarith

def fro (M : M3) := size (fun i => M i)
theorem mv (M : M3) (v : V3) : len (M *ᵥ v) ≤ fro M * len v := by
  apply mono (mul_nonneg (ss _) (nn _))
  rw [square,mul_pow,stacked,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sq,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (cauchy_abs _ _) _

def form (M : M3) (x : V3) := x ⬝ᵥ M *ᵥ x
theorem incident (M : M3) (z d : V3) (b : ℝ) (hb : fro M ≤ b) :
    form M z - form M (z+d) ≤ b*(2*(len z*len d) + len d^2) := by
  have bd (x y : V3) : -(x ⬝ᵥ M *ᵥ y) ≤ b * (len x*len y) := by
    refine (neg_le_abs _).trans ((cauchy_abs _ _).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mv _ _).trans (mul_le_mul_of_nonneg_right hb (nn _))) (nn _)
  rw [form,form,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add]
  linarith [bd z d,bd d z,bd d d]

theorem incidences (A : I → M3) (z d : I → V3) (b : ℝ) (ha : ∀ i, fro (A i) ≤ b)
    (a r : ℝ) (hz : size z ≤ a) (hd : size d ≤ r) (hb : 0 ≤ b) :
    ∑ i, (form (A i) (z i)-form (A i) (z i+d i)) ≤ b * (2*(a*r)+r^2) := by
  have hx := sum_le_sum (s := univ) (fun i _ => incident _ (z i) (d i) _ (ha i))
  rw [← mul_sum,sum_add_distrib,← mul_sum,← stacked] at hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact add_le_add (mul_le_mul_of_nonneg_left ((cs _ _).trans
    (mul_le_mul hz hd (ss _) ((ss _).trans hz))) (by norm_num)) (pow_le_pow_left₀ (ss _) hd _)

variable {k : ℕ}
def torque (σ ω : Steps k) (x : Views k) := ∑ i, (av x i) ⬝ᵥ (σ i ⨯₃ ω i)
theorem moment_error (σ ω : Steps k) (z d : Views k) (s : ℝ)
    (hs : 0 ≤ s) (hm : ∀ i, len (σ i) ≤ s) :
    torque σ ω z - torque σ ω (z+d) ≤ s * (size d * size ω) := by
  rw [torque,torque,← sum_sub_distrib]
  have hh (i : Fin k) : av (z+d) i = av z i + av d i := by
    simp only [av,mid,Pi.add_apply];module
  refine le_trans (b := ∑ i, s * (len (av d i) * len (ω i))) ?_ ?_
  · apply sum_le_sum
    intro i _
    rw [hh,add_dotProduct,sub_add_cancel_left,mul_left_comm]
    refine (neg_le_abs _).trans ((cauchy_abs _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((cross_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hm _) (nn _))) (nn _)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((cs _ _).trans (mul_le_mul_of_nonneg_right (average _) (ss _))) hs
end OSG.Window
