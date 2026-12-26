import OSGFull.RefRankRadial
import OSGFull.RefRankVariation
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type}

def eyeShift (s : Scene K P) (a : P) (i : K) (k : Fin 2) :=
  (orientation s i)ᵀ *ᵥ (sight s a i 2 • (Pi.single k.castSucc (1 : ℝ) : V3))

theorem lens_shift {q : V3} (h : q 2 ≠ 0) (k : Fin 2) :
    lens q *ᵥ (q 2 • (Pi.single k.castSucc (1:ℝ) : V3)) = Pi.single k 1 := by
  rw [mulVec_smul,mulVec_single_one]
  funext b
  fin_cases k <;> fin_cases b <;>
    simp [lens,numerator,Matrix.col,Fin.castSucc] <;> field_simp

variable [DecidableEq K]

theorem ray_initial (s : Scene K P) (a : P) (i : K) (d : DOF) :
    pointJac s 0 (initial s) a i (raySpeed s i d) =
      if d.1 = 0 then (lens (sight s a i)).col d.2 else 0 := by
  have hv : velocity (basisVector i d) i =
      if d.1 = 0 then Pi.single d.2 (1 : ℝ) else 0 := by
    rcases d with ⟨a,j⟩
    ext k
    fin_cases a <;> simp [velocity,basisVector,Pi.single_apply]
  change lens (cameraVector s 0 i (s.2.2 a)) *ᵥ
    (cameraRot s 0 i *ᵥ raySpeed s i d) = _
  rw [vector_origin,rot_origin,raySpeed,mulVec_mulVec _ (orientation s i) (orientation s i)ᵀ,
    Matrix.mul_eq_one_comm.mp (calibrated s i).1,one_mulVec,hv]
  split <;> simp

theorem radial_initial (s : Scene K P) (a : P) (i : K) (d : DOF) (r : PairData P) :
    -(∑ k, r (a,k) * pointJac s 0 (initial s) a i (raySpeed s i d) k) =
      radialRow (sight s a i) (fun j => r (a,j)) d := by
  by_cases hd : d.1 = 0 <;> simp [ray_initial,hd,radialRow,Matrix.col]

variable [Fintype K] [Fintype P] [DecidableEq P] {s : Scene K P}

theorem eye_initial (hs : visible s) (a : P) (i : K) (d : DOF) (k : Fin 2) :
    second (joint s) (0,initial s) (0,onlyPoint a (eyeShift s a i k)) (basisVector i d,0) =
      rayMotion (sight s a i) k d := by
  rw [joint_second hs,pose_zero,zero_add,mulVec_zero,add_zero]
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i]
    · simp only [stack_apply,onlyPoint_at,eyeShift,← mulVec_mulVec,
        mulVec_mulVec _ (orientation s i) (orientation s i)ᵀ,
        Matrix.mul_eq_one_comm.mp (calibrated s i).1,one_mulVec,lens_shift (hs a i).ne',
        pose_entry,if_true]
      fin_cases k <;> simp [Pi.single_apply,rayMotion]
    · intro j _ hj
      simp [pose_entry,hj]
    · simp
  · intro b _ hb
    have hz : (fun j => onlyPoint a (eyeShift s a i k) (b,j)) = 0 := by
      ext
      simp [onlyPoint,hb]
    simp only [stack_apply,hz,mulVec_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  · simp

omit [DecidableEq K] [DecidableEq P] in
theorem second_continuous (hs : visible s) (v : Points P) (u : Params K) :
    ContinuousAt (fun p : Params K × Points P => second (joint s) p (0,v) (u,0))
      (0,initial s) := by
  have hd : ContDiffAt ℝ 2 (joint s) (0,initial s) := (loss_smooth hs).of_le (by simp)
  exact (((hd.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)).clm_apply
    (continuousAt_const (y := (0,v)))).clm_apply (continuousAt_const (y := (u,0)))

end OSG.RefRank
