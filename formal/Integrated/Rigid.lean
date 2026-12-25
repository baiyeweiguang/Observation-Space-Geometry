import Integrated.Decode

namespace OSGProof
noncomputable section
open Matrix
namespace Optics

def den (w : Tri ℝ) := 1+1/4*(w 0*w 0+w 1*w 1+w 2*w 2)
theorem den_ne (w : Tri ℝ) : den w ≠ 0 := by
  unfold den
  have h : 0 < 1+(1:ℝ)/4*(w 0*w 0+w 1*w 1+w 2*w 2) := by
    nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
  exact h.ne'

theorem cay_coord (w v : Tri ℝ) (i : Fin 3) :
    cay w v i = v i + (den w)⁻¹ * (wedge w v i + 1/2 * wedge w (wedge w v) i) := rfl

theorem den_neg (w : Tri ℝ) : den (-w) = den w := by simp [den]
set_option maxHeartbeats 1600000 in
theorem cay_inverse (w v : Tri ℝ) : cay (-w) (cay w v) = v := by
  have h := den_ne w
  funext i
  fin_cases i <;> simp [cay_coord,wedge,den_neg] <;> field_simp <;> unfold den <;> ring

theorem cay_sub (w v u : Tri ℝ) : cay w (v-u) = cay w v-cay w u := by
  funext i
  fin_cases i <;> simp [cay_coord,wedge] <;> ring

set_option maxHeartbeats 2000000 in
theorem cay_norm (w v : Tri ℝ) : cay w v ⬝ᵥ cay w v = v ⬝ᵥ v := by
  have h := den_ne w
  simp [dotProduct,Fin.sum_univ_succ,cay_coord,wedge]
  field_simp
  unfold den
  ring

theorem cay_distance (w u v : Tri ℝ) :
    energy (cay w u - cay w v) = energy (u-v) := by
  rw [← cay_sub]
  exact cay_norm _ _

theorem rot_distance (A : Matrix (Fin 3) (Fin 3) ℝ) (h : Aᵀ*A=1) (u v : Tri ℝ) :
    energy (A *ᵥ u-A *ᵥ v) = energy (u-v) := by
  rw [← mulVec_sub]
  unfold energy
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,h,one_mulVec]
end Optics

namespace Scene
open Optics
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I]
variable (G : Scene I K O)
def F (z : Z I K) (i j : Pose I) (x : Tri ℝ) := G.leg z i (j,false) x
def Bwd (z : Z I K) (i j : Pose I) (x : Tri ℝ) := G.leg z j (i,true) x

omit [Fintype I] [Fintype K] [DecidableEq I] in
theorem rel_orth (h : G.orth) (i j : Pose I) :
    (G.rot j * (G.rot i)ᵀ)ᵀ * (G.rot j * (G.rot i)ᵀ) = 1 := by
  have hi : G.rot i * (G.rot i)ᵀ = 1 := Matrix.mul_eq_one_comm.mp (h i)
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (G.rot j)ᵀ,
      h j,Matrix.one_mul,hi]

theorem undo (h : G.orth) (z : Z I K) (i j : Pose I) (x : Tri ℝ) :
    G.Bwd z i j (G.F z i j x) = x := by
  simp only [F,Bwd,leg, Bool.false_eq_true, if_false,if_true,cay_inverse,mulVec_mulVec]
  have ha : (G.edge i j).1ᵀ * (G.edge i j).1 = 1 := G.rel_orth h i j
  rw [ha,one_mulVec,sub_add_cancel]

theorem redo (h : G.orth) (z : Z I K) (i j : Pose I) (x : Tri ℝ) :
    G.F z i j (G.Bwd z i j x) = x := by
  have ha : (G.edge i j).1 * (G.edge i j).1ᵀ = 1 := Matrix.mul_eq_one_comm.mp (G.rel_orth h i j)
  simp only [F,Bwd,leg,Bool.false_eq_true,if_false,if_true,add_sub_cancel_right,mulVec_mulVec]
  rw [ha,one_mulVec]
  simpa only [neg_neg] using cay_inverse (-readV (G.edge i j).2.1 z) x

theorem leg_isometry (h : G.orth) (z : Z I K) (i j : Pose I) (x y : Tri ℝ) :
    energy (G.F z i j x - G.F z i j y) = energy (x-y) := by
  simp only [F,leg,Bool.false_eq_true,if_false, cay_distance]
  have ha : (G.edge i j).1ᵀ * (G.edge i j).1 = 1 := G.rel_orth h i j
  rw [rot_distance _ ha,sub_sub_sub_cancel_right]
end Scene
end
end OSGProof
