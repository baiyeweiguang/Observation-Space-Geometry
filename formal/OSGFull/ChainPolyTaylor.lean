import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
open Filter Asymptotics
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def second (f : E → ℝ) (a : E) := fderiv ℝ (fderiv ℝ f) a
def jet (f : E → ℝ) (a x : E) :=
  f a + fderiv ℝ f a (x-a) + (1/2:ℝ)*second f a (x-a) (x-a)

theorem jet_at (f : E → ℝ) (a : E) : jet f a a = f a := by simp [jet]

theorem jet_derivative (f : E → ℝ) (a : E) (h : ContDiffAt ℝ 2 f a) (x : E) :
    HasFDerivAt (jet f a) (fderiv ℝ f a + second f a (x-a)) x := by
  have hsym : ∀ v w, second f a v w = second f a w v :=
    (h.isSymmSndFDerivAt (by norm_num)).eq
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have hq := (((second f a).hasFDerivAt.comp x ht).clm_apply ht).const_mul (1/2:ℝ)
  have hl := ((fderiv ℝ f a).hasFDerivAt.comp x ht).const_add (f a)
  convert hl.add hq using 1
  ext v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,
    id_eq,Function.comp_apply,smul_eq_mul]
  rw [hsym v]
  ring

theorem taylor (f : E → ℝ) (a : E) (h : ContDiffAt ℝ 2 f a) :
    (fun x => f x - jet f a x) =o[𝓝 a] fun x => ‖x-a‖^2 := by
  let d := fun x => fderiv ℝ f x - fderiv ℝ f a - second f a (x-a)
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hsmall : d =o[𝓝 a] fun x => ‖x-a‖^1 := by
    simp only [pow_one]
    exact (hasFDerivAtFilter_iff_isLittleO.mp hd).norm_right
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp (h.eventually (by norm_num))
  have hh (x) (hx : x ∈ Metric.ball a r) :
      HasFDerivWithinAt (fun y => f y - jet f a y) (d x) (Metric.ball a r) x := by
    unfold d
    rw [sub_sub]
    exact (((hr' x hx).differentiableAt (by norm_num)).hasFDerivAt.sub
      (jet_derivative f a h x)).hasFDerivWithinAt
  have ht := (convex_ball a r).isLittleO_pow_succ (Metric.mem_ball_self hr) hh
    (hsmall.mono nhdsWithin_le_nhds)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds a hr)] at ht
  simpa only [jet_at,sub_self,sub_zero] using ht

end OSG.ChainPoly
