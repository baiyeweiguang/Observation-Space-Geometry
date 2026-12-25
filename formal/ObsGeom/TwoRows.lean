import ObsGeom.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
/-! The exact distance to the intersection of two independent hyperplanes.
The formula is expressed directly in the two row vectors, in arbitrary dimension. -/
noncomputable section
namespace ObsGeom
open Matrix
variable {E : Type*} [Fintype E]

def delta2 (r s : E → ℝ) := (r ⬝ᵥ r)*(s ⬝ᵥ s) - (r ⬝ᵥ s)^2

def numerator2 (r s u : E → ℝ) :=
  (s ⬝ᵥ s)*(r ⬝ᵥ u)^2 + (r ⬝ᵥ r)*(s ⬝ᵥ u)^2 -
    2*(r ⬝ᵥ s)*(r ⬝ᵥ u)*(s ⬝ᵥ u)

def normal2 (r s u : E → ℝ) :=
   ((s ⬝ᵥ s)*(r ⬝ᵥ u) - (r ⬝ᵥ s)*(s ⬝ᵥ u)) • r +
   ((r ⬝ᵥ r)*(s ⬝ᵥ u) - (r ⬝ᵥ s)*(r ⬝ᵥ u)) • s

theorem normal2_rows (r s u : E → ℝ) :
    r ⬝ᵥ normal2 r s u = delta2 r s * (r ⬝ᵥ u) ∧
    s ⬝ᵥ normal2 r s u = delta2 r s * (s ⬝ᵥ u) := by
  simp only [normal2,delta2,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm s r]
  constructor <;> ring

theorem normal2_energy (r s u : E → ℝ) :
    normal2 r s u ⬝ᵥ normal2 r s u = delta2 r s * numerator2 r s u := by
  obtain ⟨h,k⟩ := normal2_rows r s u
  conv_lhs => lhs; unfold normal2
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct, h,k]
  simp only [smul_eq_mul,numerator2]
  ring

theorem normal2_exact (r s u : E → ℝ) (hd : 0 < delta2 r s) :
    ∃ p, r ⬝ᵥ p = 0 ∧ s ⬝ᵥ p = 0 ∧
    delta2 r s * ((u-p) ⬝ᵥ (u-p)) = numerator2 r s u := by
  obtain ⟨h,k⟩ := normal2_rows r s u
  let w := (delta2 r s)⁻¹ • normal2 r s u
  refine ⟨u-w,?_,?_,?_⟩
  · unfold w
    rw [dotProduct_sub, dotProduct_smul, h, smul_eq_mul, inv_mul_cancel_left₀ hd.ne',sub_self]
  · unfold w
    rw [dotProduct_sub, dotProduct_smul, k, smul_eq_mul, inv_mul_cancel_left₀ hd.ne',sub_self]
  · unfold w
    rw [sub_sub_cancel, smul_dotProduct,dotProduct_smul, normal2_energy,
        smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hd.ne',mul_inv_cancel_left₀ hd.ne']

theorem normal2_lower (r s u p : E → ℝ) (hd : 0 < delta2 r s)
    (hr : r ⬝ᵥ p = 0) (hs : s ⬝ᵥ p = 0) :
    numerator2 r s u ≤ delta2 r s * ((u-p) ⬝ᵥ (u-p)) := by
  let w := normal2 r s u
  have hw : w ⬝ᵥ (u-p) = numerator2 r s u := by
    simp only [w, normal2, numerator2, add_dotProduct, smul_dotProduct, dotProduct_sub,
      hr, hs, smul_eq_mul]
    ring
  have hn : w ⬝ᵥ w = delta2 r s * numerator2 r s u := normal2_energy r s u
  have ha (x : E → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  generalize u-p = e at hw ⊢
  have hx := ha (w - delta2 r s • e)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul, dotProduct_comm e w, hw, hn] at hx
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith
end ObsGeom
