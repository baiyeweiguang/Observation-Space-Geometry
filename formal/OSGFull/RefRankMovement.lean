import OSGFull.RefRankPositive
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem spin_path (w q v : V3) :
    HasDerivAt (fun t => Pose.rot (-w) t *ᵥ along q v t) (q ⨯₃ w + v) 0 := by
  have h : HasDerivAt (fun t => Pose.rot (-w) t *ᵥ along q v t)
      (Pose.skew (-w) *ᵥ along q v 0 + Pose.rot (-w) 0 *ᵥ v) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ =>
      (Pose.rot_rate (-w) i j).fun_mul (hasDerivAt_pi.mp (along_rate q v) j)
  rw [along_zero,Pose.rot_zero,one_mulVec,Pose.spin,map_neg,LinearMap.neg_apply,cross_anticomm] at h
  exact h

variable {K P : Type}

theorem vector_line (s : Scene K P) (x : Params K) (a : P) (i : K) (w : V3) (t : ℝ) :
    cameraVector s (t • x) i (s.2.2 a + t • w) =
      Pose.rot (-angular x i) t *ᵥ
        along (sight s a i) (orientation s i *ᵥ w + velocity x i) t := by
  have h1 : angular (t • x) i = t • angular x i := rfl
  have h2 : velocity (t • x) i = t • velocity x i := rfl
  rw [cameraVector,cameraRot,cameraCenter,h1,h2,← smul_neg,LocalFamily.rot_scale,
    ← mulVec_mulVec,sub_sub_eq_add_sub,add_sub_right_comm,
    add_sub_right_comm (s.2.2 a)]
  congr 1
  rw [mulVec_add,mulVec_add,mulVec_mulVec,
    Matrix.mul_eq_one_comm.mp (calibrated s i).1,one_mulVec,mulVec_smul,along,
    sight,smul_add,add_assoc]

theorem motion_apply (q : V3) (x : Params K) (i : K) :
    motion q *ᵥ (fun j => x (i,j)) = velocity x i + q ⨯₃ angular x i := by
  rw [← Pose.spin]
  funext j
  fin_cases j <;> simp [motion,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,turn,
    Pose.skew,velocity,angular]

theorem vector_rate (s : Scene K P) (x : Params K) (a : P) (i : K) (w : V3) :
    HasDerivAt (fun t : ℝ => cameraVector s (t • x) i (s.2.2 a + t • w))
      (motion (sight s a i) *ᵥ (fun j => x (i,j)) + orientation s i *ᵥ w) 0 := by
  simp only [vector_line,motion_apply]
  convert spin_path (angular x i) (sight s a i) (orientation s i *ᵥ w + velocity x i) using 1
  abel

end OSG.RefRank
