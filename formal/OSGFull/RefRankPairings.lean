import OSGFull.RefRankJoint
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [DecidableEq K]

def basisVector (i : K) (j : DOF) : Params K := Pi.single (i,j) 1

omit [DecidableEq K] in
theorem pose_zero (s : Scene K P) : poseRate s 0 = 0 := by
  funext r
  simp [poseRate,mulVec,dotProduct]

theorem pose_entry (s : Scene K P) (i : K) (d : DOF) (r : P × K × Fin 2) :
    poseRate s (basisVector i d) r =
      if r.2.1 = i then (lens (sight s r.1 i) * motion (sight s r.1 i)) r.2.2 d else 0 := by
  rcases r with ⟨a,k,b⟩
  by_cases h : k = i
  · subst k
    have he : (fun j => basisVector i d (i,j)) = Pi.single d (1:ℝ) := by
      funext j
      simp [basisVector,Pi.single_apply]
    simp [poseRate,he]
  · have he : (fun j => basisVector i d (k,j)) = 0 := by
      funext j
      simp [basisVector,h]
    simp [poseRate,he,h]

variable [Fintype K] [Fintype P]

theorem disjoint_pose (s : Scene K P) {i j : K} (hij : i ≠ j) (d e : DOF) :
    poseRate s (basisVector i d) ⬝ᵥ poseRate s (basisVector j e) = 0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : r.2.1 = i
  · rw [pose_entry s j,if_neg (h.trans_ne hij),mul_zero]
  · rw [pose_entry s i,if_neg h,zero_mul]

variable [DecidableEq P]

theorem coupling (s : Scene K P) (i : K) (d : DOF) :
    (stack (orientation s) (sight s))ᵀ *ᵥ poseRate s (basisVector i d) =
      (block (orientation s) (sight s)).col (i,d) := by
  funext a
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,transpose_apply]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single i]
    · simp only [stack,Matrix.of_apply,ite_true,pose_entry,Matrix.col,block,feature]
      rfl
    · intro k _ hk
      simp [pose_entry,hk]
    · simp
  · intro b _ hb
    simp [stack,hb]
  · simp

end OSG.RefRank
