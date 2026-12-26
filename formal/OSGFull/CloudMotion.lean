import OSGFull.CloudJet
open Matrix ObsGeom Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud

def mid (a b : V3) := (1/2:ℝ) • (a+b)
def rigidStep (p a w u : V3) :=
  Pose.rot w 1 *ᵥ (p+a) + (Pose.left w 1)⁻¹ *ᵥ u

theorem cayley_edge (p a b w u : V3) (h : p+b = rigidStep p a w u) :
    b-a = (-(p ⨯₃ w) + u) + (w ⨯₃ mid a b) := by
  have he := congrArg (Matrix.mulVec (Pose.left w 1)) h
  simp only [rigidStep,Pose.rot,mulVec_add,mulVec_mulVec,← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (Pose.left_unit w 1)),
      Matrix.one_mul,one_mulVec] at he
  simp only [Pose.left,transpose_sub,transpose_one,transpose_smul,Pose.skew_transpose,
    Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.neg_mulVec,one_mulVec,Pose.spin] at he
  rw [cross_anticomm p w,mid,map_smul,map_add]
  linear_combination (norm := module) he

theorem acceleration (p : V3) (a b w u : ℝ → V3)
    (ha : smooth a) (hb : smooth b) (hw : smooth w) (hu : smooth u)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hw0 : w 0 = 0)
    (h : ∀ᶠ t in 𝓝 0, p+b t = rigidStep p (a t) (w t) (u t)) :
    acc b - acc a = (-(p ⨯₃ acc w) + acc u) +
      (2:ℝ) • (deriv w 0 ⨯₃ mid (deriv a 0) (deriv b 0)) := by
  let y := fun t => mid (a t) (b t)
  let M := (1/2:ℝ) • (ContinuousLinearMap.id ℝ V3)
  let N := -(crossL p)
  have hy : smooth y := M.contDiff.contDiffAt.comp 0 (ha.add hb)
  have hy0 : y 0 = 0 := by simp [y,mid,ha0,hb0]
  have yd : deriv y 0 = mid (deriv a 0) (deriv b 0) :=
    (M.hasFDerivAt.comp_hasDerivAt 0 ((ha.differentiableAt (by norm_num)).hasDerivAt.fun_add
      (hb.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hc : smooth (fun t => N (w t)) := N.contDiff.contDiffAt.comp 0 hw
  have hm : smooth (fun t => crossL (w t) (y t)) :=
    (crossL.contDiff.contDiffAt.comp 0 hw).clm_apply hy
  have heq : (fun t => b t-a t) =ᶠ[𝓝 0]
      (fun t => (N (w t)+u t) + crossL (w t) (y t)) :=
    h.mono fun t ht => cayley_edge p _ _ _ _ ht
  have hh : acc (fun t => b t-a t) = acc (fun t => (N (w t)+u t) + crossL (w t) (y t)) :=
    heq.deriv.deriv_eq
  rw [acc_diff hb ha,acc_sum (hc.add hu) hm,acc_sum hc hu,acc_linear N hw,
    acc_product crossL hw hy hw0 hy0,yd] at hh
  exact hh
end OSG.Cloud
