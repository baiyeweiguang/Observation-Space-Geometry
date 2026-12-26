import OSGFull.WindowDeviation
import OSGFull.CloudDepth
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window

theorem weighted (q t d x y : ℝ) (hq : 0 < q) (ht : |t| ≤ d) :
    -d*(q*x^2+y^2/q) ≤ 2*t*x*y := by
  have H := OSGWindows.mixed (q*x) y t d (abs_le.mp ht).1 (abs_le.mp ht).2
  apply le_of_mul_le_mul_right _ hq
  field_simp
  linarith only [H]

theorem depth_bounds (r ρ : ℝ) (hr : 0 < r) (hρ : 0 ≤ ρ) (hp : ρ < 1)
    (h : |r-1| ≤ ρ) : 1/(1+ρ) ≤ r⁻¹ ∧ |r⁻¹-1| ≤ ρ/(1-ρ) := by
  have hh := abs_le.mp h
  constructor
  · rw [← one_div r]
    exact one_div_le_one_div_of_le hr (by linarith)
  · rw [show r⁻¹-1 = -(r-1)/r by field_simp;ring,abs_div,abs_neg,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right h hr.le).trans (div_le_div_of_nonneg_left hρ (by linarith) (by linarith))

def lower (J : M3) (β a : V3) (u ρ q : ℝ) :=
  (u/(1+ρ)^2) • (Jᵀ * J) + vecMulVec β a + vecMulVec a β -
  (ρ/(1-ρ)) • (q • vecMulVec β β + q⁻¹ • vecMulVec a a)

theorem evaluation (J : M3) (β a x : V3) (u ρ q : ℝ) :
    form (lower J β a u ρ q) x =
      u*(1/(1+ρ))^2 * (len (J *ᵥ x))^2 + 2*(β ⬝ᵥ x)*(a ⬝ᵥ x) -
      (ρ/(1-ρ))*(q*(β ⬝ᵥ x)^2+(a ⬝ᵥ x)^2/q) := by
  have ht (y z : ℝ) : MulOpposite.op y • z = z * y := rfl
  have HH : x ⬝ᵥ (Jᵀ*J) *ᵥ x = (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [form,lower,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,ht,
    HH,dotProduct_comm x β,dotProduct_comm x a,square,div_eq_mul_inv,← inv_pow]
  ring

theorem matrix_bound (J : M3) (β a x : V3) (u ρ q r : ℝ)
    (hu : 0 ≤ u) (hq : 0 < q) (hr : 0 < r) (hρ : 0 ≤ ρ) (hp : ρ < 1)
    (h : |r-1| ≤ ρ) :
    form (lower J β a u ρ q) x ≤
      u*r⁻¹^2 * len (J *ᵥ x)^2 + 2*r⁻¹*(β ⬝ᵥ x)*(a ⬝ᵥ x) := by
  obtain ⟨hj,ht⟩ := depth_bounds r ρ hr hρ hp h
  have hm := weighted q _ _ (β ⬝ᵥ x) (a ⬝ᵥ x) hq ht
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hj 2) hu) (sq_nonneg (len (J *ᵥ x)))
  rw [evaluation]
  linarith only [hm,hv]
end OSG.Window
