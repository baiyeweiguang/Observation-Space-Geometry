import OSGFull.ManyValue
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many

theorem rank_three (A : M3) (e : V3) (v : V3) :
    D A = A.det^2 ∧ normal A e = norm2 (A.adjugate *ᵥ e) ∧ tangential A v = 0 := by
  have hd : D A = A.det^2 := by rw [D,G,det_mul,det_transpose,sq]
  refine ⟨hd,?_,?_⟩
  · rw [normal,G,adjugate_mul_distrib,← adjugate_transpose,← mulVec_mulVec,
      dotProduct_mulVec,vecMul_transpose]
    rfl
  · have hl : L A = 0 := by
      rw [L,hd,G,adjugate_mul_distrib,← Matrix.mul_assoc,Matrix.mul_assoc _ A.adjugate A,
        mul_adjugate,adjugate_mul,det_transpose,Matrix.smul_mul,Matrix.one_mul,smul_smul,sq,
        sub_self]
    rw [tangential,hl,zero_mulVec,dotProduct_zero]

theorem cofactor (A : M3) (e : V3) :
    A.adjugate *ᵥ e = e 0 • crossProduct (A 1) (A 2) +
      e 1 • crossProduct (A 2) (A 0) + e 2 • crossProduct (A 0) (A 1) := by
  funext i
  fin_cases i <;> simp [adjugate_fin_three,cross_apply,Fin.sum_univ_three,mulVec,dotProduct] <;> ring

def cramer (A : M3) (b : V3) (a : View) := A.adjugate *ᵥ discrepancy A b a.C

theorem three_normal (A : M3) (b : V3) (a : View) :
    normal A (discrepancy A b (point a)) =
    norm2 (cramer A b a) - 2*a.z*A.det*((a.U *ᵥ ray a) ⬝ᵥ cramer A b a) +
      a.z^2 * A.det^2 * norm2 (ray a) := by
  have h : A.adjugate *ᵥ discrepancy A b (point a) =
      cramer A b a - a.z • (A.det • (a.U *ᵥ ray a)) := by
    rw [discrepancy,point,mulVec_add,← sub_sub,mulVec_sub,mulVec_smul,mulVec_smul,
      mulVec_mulVec,adjugate_mul,Matrix.smul_mulVec,one_mulVec]
    rfl
  rw [(rank_three A _ 0).2.1,h]
  simp only [norm2,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    proper_dot a.rot,dotProduct_comm (cramer A b a)]
  ring

theorem axis_rotation (a : View) : axis a = a.U *ᵥ Pi.single 2 1 := by
  rw [mulVec_single]
  exact (one_smul (ℝᵐᵒᵖ) (a.U.col 2)).symm

theorem pivot_cross (a : View) : crossProduct (axis a) (a.U *ᵥ ray a) =
      a.U *ᵥ crossProduct (Pi.single 2 1) (ray a) := by
  rw [axis_rotation,ro_cross_transport a.rot]

theorem pivot_triple (a : View) (n : V3) :
    (a.U *ᵥ ray a) ⬝ᵥ crossProduct n (axis a) =
    n ⬝ᵥ a.U *ᵥ crossProduct (Pi.single 2 1) (ray a) := by
  rw [triple_product_permutation,pivot_cross]

theorem self_discrepancy (a : View) : rhs a - axis a ⬝ᵥ point a = 0 := by
  apply sub_eq_zero.mpr
  symm
  apply (depth _ _).mp
  have h := rotated a (point a)
  rw [sub_self,mulVec_zero,sub_eq_zero] at h
  rw [h]
  simp [ray]

end OSG.Many
