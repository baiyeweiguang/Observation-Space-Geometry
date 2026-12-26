import OSGFull.CloudDepth
open Matrix ObsGeom OSG.Tracks Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def line (v : X) (t : ℝ) := t • v
theorem line_zero (v : X) : line v 0 = 0 := zero_smul ℝ v
theorem line_rate (v : X) (t : ℝ) : HasDerivAt (line v) v t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const v

theorem velocity (d : X → V3) (hd : ContDiffAt ℝ 2 d 0) (v : X) :
    deriv (d ∘ line v) 0 = fderiv ℝ d 0 v :=
  ((hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_rate v 0) (line_zero v).symm).deriv

theorem restrict_smooth (d : X → V3) (hd : ContDiffAt ℝ 2 d 0) (v : X) :
    smooth (d ∘ line v) := by
  have h : ContDiffAt ℝ 2 d (line v 0) := (line_zero v).symm ▸ hd
  exact h.comp 0 (by unfold line;fun_prop)

theorem directional (f : X → V3) (hf : ContDiffAt ℝ 2 f 0) (v : X) :
    acc (f ∘ line v) = fderiv ℝ (fderiv ℝ f) 0 v v := by
  have hl : Tendsto (line v) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,line_zero] using (line_rate v 0).continuousAt
  have he : deriv (f ∘ line v) =ᶠ[𝓝 0] fun t => fderiv ℝ f (line v t) v := by
    filter_upwards [hl.eventually (hf.eventually (by norm_num))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_rate v t)).deriv
  have hh := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_rate v 0) (line_zero v).symm
  exact he.deriv_eq.trans (by simpa only [Function.comp_apply,map_zero,add_zero] using
    (hh.clm_apply (hasDerivAt_const (0:ℝ) v)).deriv)

def pull (B : ℝ) (a : Cam) (p z : V3) (d : X → V3) (s : X) :=
  camera B (atCam a p + a.R *ᵥ d s) - z

theorem remove_const (f : ℝ → V3) (a b : V3) :
    acc (fun t => f t - a) = acc (fun t => f t - b) := by
  have hh (v : V3) : deriv (fun t => f t - v) = deriv f := by
    funext t
    exact deriv_sub_const _
  rw [acc,acc,hh,hh]

theorem along_image (B : ℝ) (a : Cam) (p z : V3) (d : X → V3)
    (hz : 0 < atCam a p 2) (hd : ContDiffAt ℝ 2 d 0) (h0 : d 0 = 0) (v : X) :
    fderiv ℝ (fderiv ℝ (pull B a p z d)) 0 v v = acc (image B a p (d ∘ line v)) := by
  let q := fun s => atCam a p + a.R *ᵥ d s
  have hq : ContDiffAt ℝ 2 q 0 :=
    contDiffAt_const.add (a.R.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hd)
  have hq0 : q 0 2 ≠ 0 := by simpa [q,h0] using hz.ne'
  have hp : ContDiffAt ℝ 2 (pull B a p z d) 0 := by
    have ha : ContDiffAt ℝ 2 (fun t => camera B (q t)) 0 := by
      apply contDiffAt_pi.mpr
      intro j
      exact ((contDiffAt_pi.mp hq (pix j)).sub contDiffAt_const).div (contDiffAt_pi.mp hq 2) hq0
    exact ha.sub contDiffAt_const
  rw [← directional _ hp v]
  exact remove_const (fun t => camera B (q (line v t))) z _
end OSG.Cloud
