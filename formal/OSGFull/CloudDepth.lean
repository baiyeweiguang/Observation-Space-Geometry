import OSGFull.CloudJet
open Matrix ObsGeom OSG.Tracks Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud

def image (B : ℝ) (a : Cam) (p : V3) (d : ℝ → V3) (t : ℝ) :=
  v B (atCam a p) (atCam a p + a.R *ᵥ d t)

def beta (a : Cam) (p : V3) := (-(atCam a p 2)⁻¹) • a.R 2

theorem depth_equation (B : ℝ) (a : Cam) (p f u : V3) (hb : 0 < B)
    (hz : 0 < atCam a p 2) (hzu : 0 < (atCam a p+a.R *ᵥ u) 2) :
    let n := (J B a p)⁻¹ᵀ *ᵥ f
    let z := v B (atCam a p) (atCam a p + a.R *ᵥ u)
    n ⬝ᵥ z = f ⬝ᵥ u + (beta a p ⬝ᵥ u)*(n ⬝ᵥ z) := by
  intro n z
  have he : w B (atCam a p) (atCam a p+a.R *ᵥ u) = J B a p *ᵥ u := by
    rw [basis B _ _ hb hz hzu,add_sub_cancel_left,mulVec_mulVec];rfl
  have hl : n ⬝ᵥ w B (atCam a p) (atCam a p+a.R *ᵥ u) = f ⬝ᵥ u := by
    rw [he,dotProduct_mulVec,← mulVec_transpose,show n = (J B a p)⁻¹ᵀ *ᵥ f from rfl,
      mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (jacobian _ _ _ hb hz),
      transpose_one,one_mulVec]
  have hs : (s B (atCam a p) (atCam a p+a.R *ᵥ u))⁻¹ = 1-beta a p ⬝ᵥ u := by
    rw [scale B _ _ hb hz hzu,inv_div,beta,smul_dotProduct,smul_eq_mul,Pi.add_apply]
    change (_+a.R 2 ⬝ᵥ u)/_ = _
    field_simp
    ring
  rw [w,hs,dotProduct_smul,smul_eq_mul] at hl
  rw [← hl]
  unfold z
  ring

theorem depth_curvature (B : ℝ) (a : Cam) (p f : V3) (d : ℝ → V3)
    (hb : 0 < B) (hz : 0 < atCam a p 2) (hd : smooth d) (h0 : d 0 = 0) :
    let n := (J B a p)⁻¹ᵀ *ᵥ f
    let u := deriv d 0
    n ⬝ᵥ acc (image B a p d) = f ⬝ᵥ acc d + 2 * (beta a p ⬝ᵥ u) * (f ⬝ᵥ u) := by
  intro n u
  let q := atCam a p
  let z := fun t => q + a.R *ᵥ d t
  have hq : smooth z := by
    have hr := a.R.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp (0:ℝ) hd
    exact contDiffAt_const.add hr
  have hq0 : z 0 = q := by simp [z,h0]
  have hp : 0 < z 0 2 := by rw [hq0];exact hz
  have hI : smooth (image B a p d) := by
    have ha : smooth (fun t => camera B (z t)) := by
      apply contDiffAt_pi.mpr
      intro j
      exact ((contDiffAt_pi.mp hq (pix j)).sub contDiffAt_const).div (contDiffAt_pi.mp hq 2) hp.ne'
    exact ha.sub contDiffAt_const
  let F := fun t => dot n (image B a p d t)
  let G := fun t => dot (beta a p) (d t)
  let H := fun t => dot f (d t)
  have hF : smooth F := (dot n).contDiff.contDiffAt.comp 0 hI
  have hG : smooth G := (dot (beta a p)).contDiff.contDiffAt.comp 0 hd
  have hH : smooth H := (dot f).contDiff.contDiffAt.comp 0 hd
  have hF0 : F 0 = 0 := by simp [F,image,v,h0]
  have hG0 : G 0 = 0 := by simp [G,h0]
  have hFG : F =ᶠ[𝓝 0] fun t => H t + G t * F t := by
    filter_upwards [(contDiffAt_pi.mp hq 2).continuousAt.eventually (lt_mem_nhds hp)] with t ht
    exact depth_equation _ _ _ _ _ hb hz ht
  have hstep : deriv F 0 = f ⬝ᵥ u := by
    have h := (hH.differentiableAt (by norm_num)).hasDerivAt.fun_add
      ((hG.differentiableAt (by norm_num)).hasDerivAt.mul (hF.differentiableAt (by norm_num)).hasDerivAt)
    rw [hFG.deriv_eq]
    have h' : deriv H 0 = f ⬝ᵥ u :=
      ((dot f).hasFDerivAt.comp_hasDerivAt 0 (hd.differentiableAt (by norm_num)).hasDerivAt).deriv
    simpa only [Pi.mul_apply,hG0,hF0,mul_zero,zero_mul,add_zero,h'] using h.deriv
  have hg' : deriv G 0 = beta a p ⬝ᵥ u :=
    ((dot (beta a p)).hasFDerivAt.comp_hasDerivAt 0 (hd.differentiableAt (by norm_num)).hasDerivAt).deriv
  have he : acc F = acc H + (2:ℝ) • (deriv G 0 * deriv F 0) := by
    exact hFG.deriv.deriv_eq.trans ((acc_sum hH (hG.mul hF)).trans
      (congrArg (acc H + ·) (acc_product (ContinuousLinearMap.mul ℝ ℝ) hG hF hG0 hF0)))
  rw [hstep,hg',smul_eq_mul,← mul_assoc,show acc F = n ⬝ᵥ acc (image B a p d) from acc_linear (dot n) hI,
    show acc H = f ⬝ᵥ acc d from acc_linear (dot f) hd] at he
  exact he
end OSG.Cloud
