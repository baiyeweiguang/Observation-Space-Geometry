import OSGFull.ManyRank
import OSGFull.ManyWeights
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many
variable {R : Type} [Fintype R] [DecidableEq R]
def G (A : Table R) := A*Aᵀ
def D (A : Table R) := (G A).det
def L (A : Table R) := D A • (1:M3) - Aᵀ * (G A).adjugate * A
def Q (A : Table R) := Aᵀ * (G A)⁻¹
def tangent (A : Table R) := (1:M3) - Q A * A
def discrepancy (A : Table R) (b : R → ℝ) (p : V3) := b - A *ᵥ p
def solve (A : Table R) (b : R → ℝ) (p : V3) := p + Q A *ᵥ discrepancy A b p

theorem right_inverse (A : Table R) (h : 0 < D A) : A * Q A = 1 := by
  rw [Q,← Matrix.mul_assoc]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.ne')

theorem solves (A : Table R) (b : R → ℝ) (p : V3) (h : 0 < D A) :
    A *ᵥ solve A b p = b := by
  rw [solve,mulVec_add,mulVec_mulVec,right_inverse A h,one_mulVec,discrepancy,add_sub_cancel]

theorem orthogonal (A : Table R) (e : R → ℝ) (v : V3) (hv : A *ᵥ v = 0) :
    (Q A *ᵥ e) ⬝ᵥ v = 0 := by
  rw [Q,← mulVec_mulVec,dotProduct_comm,dotProduct_mulVec,vecMul_transpose,hv,zero_dotProduct]

theorem clear (A : Table R) (h : 0 < D A) : D A • (G A)⁻¹ = (G A).adjugate := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  exact smul_inv_smul₀ h.ne' _

theorem normal_term (A : Table R) (e : R → ℝ) (h : 0 < D A) :
    D A * norm2 (Q A *ᵥ e) = e ⬝ᵥ (G A).adjugate *ᵥ e := by
  rw [← clear A h,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,norm2]
  congr 1
  have hw : A *ᵥ (Q A *ᵥ e) = e := by rw [mulVec_mulVec,right_inverse A h,one_mulVec]
  conv_lhs => rhs; rw [Q,← mulVec_mulVec]
  rw [dotProduct_mulVec,vecMul_transpose,hw]

theorem scaling (A : Table R) (h : 0 < D A) :
    L A = D A • tangent A := by
  rw [L,tangent,smul_sub,Q,← clear A h,Matrix.mul_smul,Matrix.smul_mul]

theorem tangent_term (A : Table R) (y : V3) (h : 0 < D A) :
    D A * norm2 (tangent A *ᵥ y) = y ⬝ᵥ L A *ᵥ y := by
  have hy : A *ᵥ (tangent A *ᵥ y) = 0 := by
    rw [tangent,Matrix.sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec _ A,
      ← Matrix.mul_assoc,right_inverse _ h,Matrix.one_mul,sub_self]
  have hh := orthogonal A (A *ᵥ y) _ hy
  rw [scaling _ h,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,norm2]
  conv_lhs => rhs; lhs; rw [tangent,Matrix.sub_mulVec,one_mulVec,← mulVec_mulVec]
  rw [sub_dotProduct,hh,sub_zero]

theorem separate (A : Table R) (b : R → ℝ) (μ p : V3) (h : 0 < D A) :
    D A * norm2 (solve A b μ-p) = discrepancy A b p ⬝ᵥ (G A).adjugate *ᵥ discrepancy A b p +
      D A * norm2 (tangent A *ᵥ (μ-p)) := by
  let z := tangent A *ᵥ (μ-p)
  have hz : A *ᵥ z = 0 := by
    unfold z tangent
    rw [Matrix.sub_mulVec,one_mulVec,mulVec_sub,mulVec_mulVec _ A,← Matrix.mul_assoc,
      right_inverse _ h,Matrix.one_mul,sub_self]
  have hh := orthogonal A (discrepancy A b p) z hz
  have he : solve A b μ-p = Q A *ᵥ discrepancy A b p + z := by
    simp only [solve,discrepancy,z,tangent,Matrix.sub_mulVec,one_mulVec,
      ← mulVec_mulVec,mulVec_sub]
    abel
  rw [← normal_term A _ h,he]
  change D A * norm2 (_ + z) = _ + D A * norm2 z
  simp only [norm2,add_dotProduct,dotProduct_add,dotProduct_comm z (Q A *ᵥ discrepancy A b p),hh]
  ring
end OSG.Many
