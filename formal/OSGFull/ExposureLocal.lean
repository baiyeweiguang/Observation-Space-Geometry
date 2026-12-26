import OSGFull.Variation
import OSGFull.LegMin
import OSGFull.Contact
noncomputable section
open OSG.Flow Matrix Filter Set
open scoped Topology
namespace OSG.Exposure
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem flat {f : X → Y} (h : ContDiffAt ℝ 2 f 0) (hd : HasFDerivAt f (0 : X →L[ℝ] Y) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:X), ‖f x - f 0‖ ≤ C*‖x‖^2 := by
  obtain ⟨c,hc⟩ := Small.taylor_pair h
  have g : Tendsto (fun x : X => ((0:X),x)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [g.eventually hc] with x hx
  simp only [hd.fderiv,ContinuousLinearMap.zero_apply,sub_zero,norm_zero,zero_add,← sq] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (sq_nonneg _))

theorem coercive {H : X → Y} (h : ContDiffAt ℝ 2 H 0) (hz : H 0 = 0)
    (P : Y →L[ℝ] X) (he : P.comp (fderiv ℝ H 0) = ContinuousLinearMap.id ℝ X) :
    ∀ᶠ x in 𝓝 (0:X), ‖x‖ ≤ (2*‖P‖)*‖H x‖ := by
  have hd := (P.hasFDerivAt.comp (0:X) (h.differentiableAt (by norm_num)).hasFDerivAt).sub
    (hasFDerivAt_id (𝕜 := ℝ) (0:X))
  rw [he,sub_self] at hd
  obtain ⟨c,hc,ht⟩ := flat ((P.contDiff.contDiffAt.comp _ h).sub contDiffAt_id) hd
  have hsmall : ∀ᶠ x in 𝓝 (0:X), c*‖x‖ < 1/2 :=
    (show ContinuousAt (fun x : X => c*‖x‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [ht,hsmall] with x hx hs
  simp only [Function.comp_apply,id_eq,hz,map_zero,sub_zero] at hx
  have hr' := norm_sub_norm_le x (P (H x))
  rw [norm_sub_rev] at hr'
  nlinarith [P.le_opNorm (H x),mul_le_mul_of_nonneg_right hs.le (norm_nonneg x)]

variable {I : Type} [Fintype I]
def sqerr (v : OSG.Flow.X I) := v ⬝ᵥ v

theorem sqbound (v : OSG.Flow.X I) : ‖v‖^2 ≤ sqerr v := by
  have h : 0 ≤ sqerr v := by unfold sqerr dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht : ‖v‖ ≤ Real.sqrt (sqerr v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (Real.sq_sqrt h)

theorem minorant [FiniteDimensional ℝ X] [DecidableEq I]
    (H : X → OSG.Flow.X I) (q : X → ℝ) (hh : ContDiffAt ℝ 2 H 0) (hz : H 0 = 0)
    (hi : Function.Injective (fderiv ℝ H 0)) (hq : ContDiffAt ℝ 2 q 0) :
    ∃ v : OSG.Flow.X I, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (0:X),
      (H x = 0 → x = 0) ∧ q 0 + 2*(v ⬝ᵥ H x) ≤ q x + K*sqerr (H x) := by
  obtain ⟨p,hp⟩ := (fderiv ℝ H 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := p.toContinuousLinearMap
  have he : P.comp (fderiv ℝ H 0) = ContinuousLinearMap.id ℝ X :=
    ContinuousLinearMap.ext fun x => DFunLike.congr_fun hp x
  let L := (fderiv ℝ q 0).comp P
  have hd := (L.hasFDerivAt.comp (0:X) (hh.differentiableAt (by norm_num)).hasFDerivAt).sub
    (hq.differentiableAt (by norm_num)).hasFDerivAt
  have he' : L.comp (fderiv ℝ H 0) = fderiv ℝ q 0 := by
    rw [show L = _ from (rfl : L = (fderiv ℝ q 0).comp P),ContinuousLinearMap.comp_assoc,he]
    rfl
  rw [he',sub_self] at hd
  obtain ⟨c,hc,ht⟩ := flat ((L.contDiff.contDiffAt.comp _ hh).sub hq) hd
  refine ⟨(1/2:ℝ) • OSG.Flow.row L 0,c*(2*‖P‖)^2,by positivity,?_⟩
  filter_upwards [ht,coercive hh hz P he] with x hx h
  simp only [Function.comp_apply,hz,map_zero,Real.norm_eq_abs] at hx
  constructor
  · intro hzero
    rw [hzero,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  rw [smul_dotProduct,smul_eq_mul,row_dot,L.hasFDerivAt.fderiv]
  have hb := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hb
  have hs := hb.trans (mul_le_mul_of_nonneg_left (sqbound (H x)) (sq_nonneg _))
  linarith [(abs_le.mp hx).2,mul_le_mul_of_nonneg_left hs hc.le]

end OSG.Exposure
