import OSGFull.RefRankRegularity
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def along (x v : X) (t : ℝ) := x + t • v

theorem along_zero (x v : X) : along x v 0 = x := by simp [along]

theorem along_rate (x v : X) : HasDerivAt (along x v) v 0 := by
  unfold along
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem at_rate {f : X → Y} {x : X} (h : DifferentiableAt ℝ f x) (v : X) :
    HasDerivAt (fun t => f (along x v t)) (fderiv ℝ f x v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (along_rate x v) (along_zero x v).symm

theorem apply_rate {f : ℝ → X →L[ℝ] Y} {g : X →L[ℝ] Y} (h : HasDerivAt f g 0)
    (v : X) : HasDerivAt (fun t => f t v) (g v) 0 := by
  simpa only [map_zero,add_zero] using h.clm_apply (hasDerivAt_const (0 : ℝ) v)

theorem second_rate {f : X → Y} {x : X} (h : ContDiffAt ℝ 2 f x) (v w : X) :
    HasDerivAt (fun t => fderiv ℝ f (along x v t) w) (fderiv ℝ (fderiv ℝ f) x v w) 0 :=
  apply_rate (at_rate ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl) v) w

variable {I : Type} [Fintype I]

def least (e : X → I → ℝ) (x : X) := ∑ i, (e x i)^2 / 2

theorem least_smooth {e : X → I → ℝ} {x : X} (h : ContDiffAt ℝ 2 e x) :
    ContDiffAt ℝ 2 (least e) x := by
  unfold least
  exact ContDiffAt.sum fun i _ => ((contDiffAt_pi.mp h i).pow 2).div_const 2

theorem least_first {e : X → I → ℝ} {x : X} (h : ContDiffAt ℝ 2 e x) (v : X) :
    fderiv ℝ (least e) x v = e x ⬝ᵥ (fderiv ℝ e x v) := by
  apply (at_rate ((least_smooth h).differentiableAt (by norm_num)) v).unique
  unfold least dotProduct
  apply HasDerivAt.fun_sum
  intro i _
  have hd := hasDerivAt_pi.mp (at_rate (h.differentiableAt (by norm_num)) v) i
  have hu := ((hd.pow 2).div_const 2)
  rw [along_zero] at hu
  convert hu using 1
  ring

theorem least_second {e : X → I → ℝ} {x : X} (h : ContDiffAt ℝ 2 e x) (hz : e x = 0)
    (v w : X) : fderiv ℝ (fderiv ℝ (least e)) x v w =
      fderiv ℝ e x v ⬝ᵥ fderiv ℝ e x w := by
  have hp := second_rate (least_smooth h) v w
  have ht := (along_rate x v).continuousAt.tendsto
  rw [along_zero] at ht
  have he : (fun t => fderiv ℝ (least e) (along x v t) w) =ᶠ[𝓝 0]
      (fun t => e (along x v t) ⬝ᵥ fderiv ℝ e (along x v t) w) := by
    filter_upwards [ht.eventually (h.eventually (by norm_num))] with t hh
    exact least_first hh _
  apply (hp.congr_of_eventuallyEq he.symm).unique
  unfold dotProduct
  apply HasDerivAt.fun_sum
  intro i _
  have ha := hasDerivAt_pi.mp (at_rate (h.differentiableAt (by norm_num)) v) i
  have hb := hasDerivAt_pi.mp (second_rate h v w) i
  simpa only [along_zero,hz,Pi.zero_apply,zero_mul,add_zero] using ha.fun_mul hb

end OSG.RefRank
