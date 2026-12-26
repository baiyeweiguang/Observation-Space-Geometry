import OSGFull.RefRankSecond
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {L : X × Y → ℝ} {x : X} {z : X → Y} {F : X → ℝ}

def second (L : X → ℝ) (x v w : X) := fderiv ℝ (fderiv ℝ L) x v w

theorem vertical {y : Y} (hL : DifferentiableAt ℝ L (x,y))
    (hm : IsLocalMin (fun b => L (x,b)) y) (w : Y) :
    fderiv ℝ L (x,y) (0,w) = 0 := by
  have hg := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y (𝕜 := ℝ))
  have hh := hL.hasFDerivAt.comp y hg
  exact DFunLike.congr_fun (hm.hasFDerivAt_eq_zero hh) w

theorem graph_rate (hz : DifferentiableAt ℝ z x) (v : X) :
    HasDerivAt (fun t => (along x v t,z (along x v t))) (v,fderiv ℝ z x v) 0 :=
  (along_rate x v).prodMk (at_rate hz v)

theorem envelope_first (hL : DifferentiableAt ℝ L (x,z x))
    (hz : DifferentiableAt ℝ z x) (hm : IsLocalMin (fun b => L (x,b)) (z x)) (v : X) :
    fderiv ℝ (fun a => L (a,z a)) x v = fderiv ℝ L (x,z x) (v,0) := by
  have hg := (hasFDerivAt_id x (𝕜 := ℝ)).prodMk hz.hasFDerivAt
  have hh := hL.hasFDerivAt.comp x hg
  have he : (v,fderiv ℝ z x v) = (v,(0:Y)) + ((0:X),fderiv ℝ z x v) := by simp
  have he' := DFunLike.congr_fun hh.fderiv v
  change fderiv ℝ (fun a => L (a,z a)) x v = fderiv ℝ L (x,z x) (v,fderiv ℝ z x v) at he'
  rw [he,map_add,vertical hL hm,add_zero] at he'
  exact he'

theorem envelope_rate (hL : ContDiffAt ℝ 2 L (x,z x)) (hz : DifferentiableAt ℝ z x)
    (v : X) (w : X × Y) :
    HasDerivAt (fun t => fderiv ℝ L (along x v t,z (along x v t)) w)
      (second L (x,z x) (v,fderiv ℝ z x v) w) 0 := by
  have hD := (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact apply_rate (hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (graph_rate hz v)
    (by rw [along_zero])) w

theorem stationary_second (hL : ContDiffAt ℝ 2 L (x,z x)) (hz : DifferentiableAt ℝ z x)
    (hm : ∀ᶠ a in 𝓝 x, IsLocalMin (fun b => L (a,b)) (z a)) (v : X) (w : Y) :
    second L (x,z x) (v,fderiv ℝ z x v) (0,w) = 0 := by
  have ht := (along_rate x v).continuousAt.tendsto
  have hg := (graph_rate hz v).continuousAt.tendsto
  rw [along_zero] at ht hg
  refine (envelope_rate hL hz v (0,w)).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hm,hg.eventually (hL.eventually (by norm_num))] with t h1 h2
  exact vertical (h2.differentiableAt (by norm_num)) h1 w

theorem envelope_second (hL : ContDiffAt ℝ 2 L (x,z x)) (hz : ContDiffAt ℝ 2 z x)
    (hm : ∀ᶠ a in 𝓝 x, IsLocalMin (fun b => L (a,b)) (z a))
    (he : F =ᶠ[𝓝 x] fun a => L (a,z a)) (v w : X) :
    second F x v w = second L (x,z x) (v,fderiv ℝ z x v) (w,0) := by
  have hc := hL.comp (f := fun a => (a,z a)) x (contDiffAt_id.prodMk hz)
  have hf : ContDiffAt ℝ 2 F x := hc.congr_of_eventuallyEq he
  have ht := (along_rate x v).continuousAt.tendsto
  have hg := (graph_rate (hz.differentiableAt (by norm_num)) v).continuousAt.tendsto
  rw [along_zero] at ht hg
  refine (second_rate hf v w).unique
    ((envelope_rate hL (hz.differentiableAt (by norm_num)) v (w,0)).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hm,hg.eventually (hL.eventually (by norm_num)),
    ht.eventually (hz.eventually (by norm_num)),ht.eventually (he.fderiv (𝕜 := ℝ))] with t h1 h2 h3 h4
  exact (DFunLike.congr_fun h4 w).trans (envelope_first (h2.differentiableAt (by norm_num))
    (h3.differentiableAt (by norm_num)) h1 w)

end OSG.RefRank
