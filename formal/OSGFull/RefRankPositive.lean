import OSGFull.RefRankSecond
import OSGFull.RefRankRays
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem projection_rate {q : ℝ → V3} {v : V3} (h : HasDerivAt q v 0)
    (hn : q 0 2 ≠ 0) (k : Fin 2) :
    HasDerivAt (fun t => projection (q t) k) ((lens (q 0) *ᵥ v) k) 0 := by
  have he := (hasDerivAt_pi.mp h k.castSucc).div (hasDerivAt_pi.mp h 2) hn
  convert he using 1
  fin_cases k <;> simp [lens,numerator,mulVec,dotProduct,Fin.sum_univ_three,div_eq_mul_inv] <;> ring

variable {K P : Type}

theorem vector_shift (s : Scene K P) (x : Params K) (i : K) (X w : V3) :
    HasDerivAt (fun t : ℝ => cameraVector s x i (X + t • w)) (cameraRot s x i *ᵥ w) 0 := by
  have he (t : ℝ) : cameraVector s x i (X + t • w) =
      along (cameraVector s x i X) (cameraRot s x i *ᵥ w) t := by
    rw [cameraVector,add_sub_right_comm,mulVec_add,mulVec_smul,along,cameraVector]
  simp only [he]
  exact along_rate _ _

variable [Fintype K] [Fintype P] {s : Scene K P}

theorem errors_points (hs : visible s) :
    ContDiffAt ℝ 2 (errors s 0) (initial s) := by
  have h : ContDiff ℝ 2 (fun z : Points P => ((0 : Params K),z)) := by fun_prop
  exact ((errors_smooth (valid_origin hs)).of_le (by simp)).comp
    (f := fun z : Points P => ((0 : Params K),z)) (initial s) h.contDiffAt

variable [DecidableEq P]

theorem point_rate (hs : visible s) (w : Points P) :
    fderiv ℝ (errors s 0) (initial s) w = stack (orientation s) (sight s) *ᵥ w := by
  apply (at_rate ((errors_points hs).differentiableAt (by norm_num)) w).unique
  refine hasDerivAt_pi.mpr ?_
  rintro ⟨a,i,k⟩
  let v : V3 := fun j => w (a,j)
  have hd := vector_shift s 0 i (s.2.2 a) v
  have hn : cameraVector s 0 i (s.2.2 a + (0 : ℝ) • v) 2 ≠ 0 := by
    simpa [vector_origin] using (hs a i).ne'
  have hp := projection_rate hd hn k
  rw [zero_smul,add_zero,vector_origin,rot_origin] at hp
  rw [stack_apply,← mulVec_mulVec]
  exact hp.sub_const (projection (sight s a i) k)

theorem point_second (hs : visible s) (v w : Points P) :
    fderiv ℝ (fderiv ℝ (loss s 0)) (initial s) v w =
      v ⬝ᵥ (hessian (orientation s) (sight s) *ᵥ w) := by
  have he : loss s 0 = least (errors s 0) := funext (loss_sq s 0)
  rw [he,least_second (errors_points hs) (errors_origin s),point_rate hs,point_rate hs,
    hessian,← mulVec_mulVec,dotProduct_mulVec v,vecMul_transpose]

variable [DecidableEq K]

theorem hessian_positive (hs : visible s) (he : Exact (orientation s) (sight s))
    {v : Points P} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (loss s 0)) (initial s) v v := by
  rw [point_second hs]
  simpa using he.2.1.dotProduct_mulVec_pos hv

end OSG.RefRank
