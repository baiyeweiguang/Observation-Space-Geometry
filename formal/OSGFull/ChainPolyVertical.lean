import OSGFull.ChainPolyGrowth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
open Filter Asymptotics Module
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def grad (F : X × Y → ℝ) (z : X × Y) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ X Y)

def vertical (F : X × Y → ℝ) (z : X × Y) :=
  (fderiv ℝ (grad F) z).comp (ContinuousLinearMap.inr ℝ X Y)

theorem grad_at_min (F : X × Y → ℝ) (x : X) (y : Y)
    (h : DifferentiableAt ℝ F (x,y)) (hm : IsLocalMin (fun v => F (x,v)) y) :
    grad F (x,y) = 0 := by
  have he := (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv
  exact he.symm.trans hm.fderiv_eq_zero

theorem grad_smooth (F : X × Y → ℝ) (z : X × Y) (h : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 1 (grad F) z :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const

theorem vertical_apply (F : X × Y → ℝ) (z : X × Y) (h : ContDiffAt ℝ 2 F z) (v w : Y) :
    vertical F z v w = second F z (0,v) (0,w) := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have he := (hd.clm_comp (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.inr ℝ X Y) z)).fderiv
  unfold vertical grad
  rw [he]
  simp [second,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply]

theorem no_flat (F : X × Y → ℝ) (p : X) (a : Y) (h : ContDiffAt ℝ 2 F (p,a))
    (c : ℝ) (hc : 0 < c) (hg : ∀ᶠ y in 𝓝 a, F (p,a) + c*‖y-a‖^2 ≤ F (p,y)) (v : Y)
    (hv : second F (p,a) (0,v) (0,v) = 0) : v = 0 := by
  have hm : IsLocalMin (fun y => F (p,y)) a := by
    filter_upwards [hg] with y hy
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))) hy
  have hz := grad_at_min F p a (h.differentiableAt (by norm_num)) hm
  have h0 (w : Y) : fderiv ℝ F (p,a) (0,w) = 0 :=
    congrArg (fun L : Y →L[ℝ] ℝ => L w) hz
  have ho := isLittleO_iff.mp (taylor F (p,a) h) (show 0 < c/2 by positivity)
  have ht : Tendsto (fun t : ℝ => a + t • v) (𝓝 0) (𝓝 a) := by
    simpa using (show Continuous (fun t : ℝ => a + t • v) by fun_prop).tendsto 0
  have ht' : Tendsto (fun t : ℝ => (p,a + t • v)) (𝓝 0) (𝓝 (p,a)) :=
    tendsto_const_nhds.prodMk_nhds ht
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht0,htg,hto⟩ := (he.and (((ht.eventually hg).and
    (ht'.eventually ho)).filter_mono nhdsWithin_le_nhds)).exists
  have hsub : (p,a+t • v) - (p,a) = ((0:X),t • v) := by ext <;> simp
  have hs : second F (p,a) (0,t • v) (0,t • v) = 0 := by
    rw [show ((0:X), t • v) = t • ((0:X),v) by simp]
    simp only [map_smul,ContinuousLinearMap.smul_apply,hv,smul_zero]
  rw [jet,hsub,h0,hs,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)] at hto
  have hn : ‖((0:X),t • v)‖ = ‖t • v‖ := by simp [Prod.norm_def]
  rw [hn] at hto
  rw [add_sub_cancel_left] at htg
  by_contra hv0
  have hpos := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ht0 hv0)))
  linarith [(abs_le.mp hto).2]

theorem vertical_bijective [FiniteDimensional ℝ Y] (F : X × Y → ℝ)
    (p : X) (a : Y) (h : ContDiffAt ℝ 2 F (p,a)) (c : ℝ) (hc : 0 < c)
    (hg : ∀ᶠ y in 𝓝 a, F (p,a) + c*‖y-a‖^2 ≤ F (p,y)) :
    Function.Bijective (vertical F (p,a)) := by
  let A := (vertical F (p,a)).toLinearMap
  have hi : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    apply no_flat F p a h c hc hg
    rw [← vertical_apply F _ h]
    exact congrArg (fun L : Y →L[ℝ] ℝ => L v) hv
  have hf : finrank ℝ Y = finrank ℝ (Y →L[ℝ] ℝ) :=
    (finrank_linearMap_self ℝ ℝ Y).symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) hf).mp hi⟩

end OSG.ChainPoly
