import OSGFull.RefRankVertical
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [DecidableEq K] [Fintype K]

def raySpeed (s : Scene K P) (i : K) (d : DOF) :=
  (orientation s i)ᵀ *ᵥ velocity (basisVector i d) i

theorem ray_vary (s : Scene K P) (x : Params K) (w : Points P) (a : P)
    (i : K) (d : DOF) (t : ℝ) :
    rayAt s (along x (basisVector i d) t) w a i =
      rayAt s x w a i + t • raySpeed s i d := by
  have hv : velocity (along x (basisVector i d) t) i =
      velocity x i + t • velocity (basisVector i d) i := rfl
  rw [rayAt,cameraCenter,hv,mulVec_add,mulVec_smul,rayAt,cameraCenter,raySpeed]
  abel

theorem gradient_disjoint (s : Scene K P) (x : Params K) (w : Points P) (a : P)
    {i j : K} (h : j ≠ i) (d : DOF) (t : ℝ) (v : V3) :
    rayGradient s (along x (basisVector i d) t) w a j v = rayGradient s x w a j v := by
  have hv : velocity (along x (basisVector i d) t) j = velocity x j := by
    ext
    simp [velocity,along,basisVector,h]
  have ha : angular (along x (basisVector i d) t) j = angular x j := by
    ext
    simp [angular,along,basisVector,h]
  simp only [rayGradient,errors,residual,pointJac,cameraVector,cameraRot,ha,cameraCenter,hv]

theorem gradient_vary (s : Scene K P) (x : Params K) (w : Points P) (a : P)
    (i : K) (d : DOF) (t : ℝ) :
    rayGradient s (along x (basisVector i d) t) w a i (rayAt s x w a i) =
      -t * rayGradient s (along x (basisVector i d) t) w a i (raySpeed s i d) := by
  let y := along x (basisVector i d) t
  have hh := jac_ray s y w a i
  have he : pointJac s y w a i (rayAt s x w a i) =
      -(t • pointJac s y w a i (raySpeed s i d)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [show rayAt s y w a i = _ from ray_vary s x w a i d t] at hh
    simpa only [pointJac,mulVec_add,mulVec_smul] using hh
  change rayGradient s y w a i _ = -t * rayGradient s y w a i _
  simp only [rayGradient,he,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [Fintype P] [DecidableEq P] {s : Scene K P} {x : Params K} {w : Points P}

theorem gradient_difference (h : valid s x w) (a : P) (i : K) (d : DOF)
    (t : ℝ) (ht : valid s (along x (basisVector i d) t) w) :
    fderiv ℝ (joint s) (along x (basisVector i d) t,w)
      (0,onlyPoint a (rayAt s x w a i)) -
    fderiv ℝ (joint s) (x,w) (0,onlyPoint a (rayAt s x w a i)) =
      -t * rayGradient s (along x (basisVector i d) t) w a i (raySpeed s i d) := by
  rw [vertical_rate ht,vertical_rate h,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [gradient_vary]
    have hz : rayGradient s x w a i (rayAt s x w a i) = 0 := by simp [rayGradient,jac_ray]
    rw [hz,sub_zero]
  · intro j _ hj
    rw [gradient_disjoint s x w a hj,sub_self]
  · simp

/-- The ray is a moving null direction of a single projection.
    Differentiating this fact gives an exact mixed-Hessian row. -/
theorem radial (h : valid s x w) (a : P) (i : K) (d : DOF) :
    second (joint s) (x,w) (0,onlyPoint a (rayAt s x w a i)) (basisVector i d,0) =
      -rayGradient s x w a i (raySpeed s i d) := by
  have hd : ContDiffAt ℝ 2 (joint s) (x,w) := (loss_smooth_at h).of_le (by simp)
  rw [second,hd.isSymmSndFDerivAt (by simp) _ _]
  apply (second_rate hd (basisVector i d,0) (0,onlyPoint a (rayAt s x w a i))).unique
  have ht : Tendsto (fun t => (along x (basisVector i d) t,w)) (𝓝[≠] 0) (𝓝 (x,w)) := by
    have hh := ((along_rate x (basisVector i d)).continuousAt.prodMk
      (continuousAt_const (y := w))).tendsto
    rw [along_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hg := (gradient_continuous h a i (raySpeed s i d)).tendsto.comp ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hg.neg.congr'
  filter_upwards [ht.eventually (valid_local h),self_mem_nhdsWithin] with t hh hn
  have ht' : t ≠ 0 := hn
  have ha : along (x,w) (basisVector i d,0) t = (along x (basisVector i d) t,w) := by
    simp [along]
  rw [zero_add,along_zero,ha,gradient_difference h a i d t hh,smul_eq_mul]
  simp only [Function.comp_apply]
  field_simp

end OSG.RefRank
