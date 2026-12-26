import OSGFull.NormalLeftDiff
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem left_near (hk : Smooth K a) (q : Fin r → Y)
    {W : X × Coord r → Coord r} (hw : Smooth W (a.1,0)) (h0 : W (a.1,0) = 0)
    (he : ∀ᶠ b : X × Coord r in 𝓝 (a.1,0), shear K a q (b.1,W b) = b) :
    ∀ᶠ b : X × Coord r in 𝓝 (a.1,0), ∀ u v, fderiv ℝ (left K a q W) b (u,v) =
      gradX K (b.1,a.2 + combination q (W b)) u + Leg.pair (W b) v := by
  let y := fun b => a.2 + combination q (W b)
  have hy : Tendsto y (𝓝 (a.1,0)) (𝓝 a.2) := by
    have h := (tendsto_const_nhds (x := a.2)).add
      (((combination q).continuous.tendsto _).comp hw.atPoint.continuousAt.tendsto)
    simpa [h0,y,Function.comp_def] using h
  have h1 := (continuousAt_fst (p := (a.1,(0 : Coord r)))).tendsto.prodMk_nhds hy
  have h2 := (tendsto_const_nhds (x := a.1)).prodMk_nhds hy
  filter_upwards [h1.eventually hk,h2.eventually hk,hw,he] with b hb hb0 hbw hbe
  exact left_diff q (hb.differentiableAt (by simp)) (hb0.differentiableAt (by simp))
    (hbw.differentiableAt (by simp)) hbe

theorem eval_deriv {f : X → ℝ} {g : Y → X} {x : Y}
    (hf : Smooth f (g x)) (hg : DifferentiableAt ℝ g x) (k : X) (d : Y →L[ℝ] ℝ)
    (he : ∀ᶠ b in 𝓝 x, fderiv ℝ f (g b) k = d b) (h : Y) :
    fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x h) k = d h := by
  have hD := ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp x
    ((hf.grad.atPoint.differentiableAt (by simp)).hasFDerivAt.comp x hg.hasFDerivAt))
  exact DFunLike.congr_fun (hD.unique (d.hasFDerivAt.congr_of_eventuallyEq he)) h

theorem left_hessian (hk : Smooth K a) (q : Fin r → Y)
    {W : X × Coord r → Coord r} (hw : Smooth W (a.1,0)) (h0 : W (a.1,0) = 0)
    (he : ∀ᶠ b : X × Coord r in 𝓝 (a.1,0), shear K a q (b.1,W b) = b)
    (h k : Coord r) : fderiv ℝ (fderiv ℝ (left K a q W)) (a.1,0) (0,h) (0,k) =
      Leg.pair h k := by
  let g := fun t : Coord r => (a.1,t)
  have hd : HasFDerivAt g (ContinuousLinearMap.inr ℝ X (Coord r)) 0 :=
    (hasFDerivAt_const a.1 (0 : Coord r) (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have he' : ∀ᶠ t in 𝓝 (0 : Coord r),
      fderiv ℝ (left K a q W) (g t) (0,k) = Leg.pair k t := by
    filter_upwards [hd.continuousAt.eventually (left_near hk q hw h0 he),
      hd.continuousAt.eventually he] with t ht heq
    have hh := congrArg Prod.snd heq
    change W (g t) + response K a q (a.1,W (g t)) - response K a q (a.1,W (g t)) = t at hh
    rw [add_sub_cancel_right] at hh
    rw [ht,map_zero,zero_add,hh,pair_sym]
  have hh := eval_deriv (g := g) (left_smooth hk q hw h0) hd.differentiableAt
    (0,k) (Leg.pair k) he' h
  rw [hd.fderiv,pair_sym k h] at hh
  exact hh

end OSG.Normal
