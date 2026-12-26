import OSGFull.ChainPolyVertical
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem branch [CompleteSpace X] [FiniteDimensional ℝ Y] (F : X × Y → ℝ)
    (p : X) (a : Y) (h : ContDiffAt ℝ 2 F (p,a)) (c : ℝ) (hc : 0 < c)
    (hg : ∀ᶠ y in 𝓝 a, F (p,a) + c*‖y-a‖^2 ≤ F (p,y)) :
    ∃ g : X → Y, g p = a ∧ ContDiffAt ℝ 1 g p ∧
      (∀ᶠ x in 𝓝 p, grad F (x,g x) = 0) ∧
      (∀ᶠ z in 𝓝 (p,a), grad F z = 0 → g z.1 = z.2) := by
  letI := FiniteDimensional.complete ℝ Y
  have hm : IsLocalMin (fun y => F (p,y)) a := by
    filter_upwards [hg] with y hy
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))) hy
  have h0 := grad_at_min F p a (h.differentiableAt (by norm_num)) hm
  have hs := grad_smooth F (p,a) h
  have hi : IsContDiffImplicitAt 1 (grad F) (fderiv ℝ (grad F) (p,a)) (p,a) :=
    ⟨(hs.differentiableAt le_rfl).hasFDerivAt,hs,vertical_bijective F p a h c hc hg,le_rfl⟩
  let g := hi.implicitFunction
  have hu : ∀ᶠ z in 𝓝 (p,a), grad F z = 0 → g z.1 = z.2 := by
    have he : ∀ᶠ z in 𝓝 (p,a), hi.implicitFunctionData.implicitFunction z.1 (grad F z) = z :=
      hi.implicitFunctionData.implicitFunction_apply_image
    filter_upwards [he] with z hz hgrad
    unfold g
    rw [hi.implicitFunction_def]
    change (hi.implicitFunctionData.implicitFunction z.1 (grad F (p,a))).2 = z.2
    rw [h0,← hgrad,hz]
  refine ⟨g,hu.self_of_nhds h0,hi.contDiffAt_implicitFunction,?_,hu⟩
  have he := hi.apply_implicitFunction
  rw [h0] at he
  exact he

theorem envelope_derivative (F : X × Y → ℝ) (g : X → Y) (x : X)
    (hf : DifferentiableAt ℝ F (x,g x)) (hg : DifferentiableAt ℝ g x)
    (h0 : grad F (x,g x) = 0) :
    HasFDerivAt (fun u => F (u,g u))
      ((fderiv ℝ F (x,g x)).comp (ContinuousLinearMap.inl ℝ X Y)) x := by
  have he := hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hg.hasFDerivAt)
  convert he using 1
  ext v
  have hz : fderiv ℝ F (x,g x) (0,fderiv ℝ g x v) = 0 :=
    congrArg (fun L : Y →L[ℝ] ℝ => L (fderiv ℝ g x v)) h0
  change fderiv ℝ F (x,g x) (v,0) = fderiv ℝ F (x,g x) (v,fderiv ℝ g x v)
  rw [show (v,fderiv ℝ g x v) = (v,(0:Y))+(0,fderiv ℝ g x v) by simp,map_add,hz,add_zero]

theorem envelope (F : X × Y → ℝ) (g : X → Y) (p : X)
    (hf : ContDiffAt ℝ 2 F (p,g p)) (hg : ContDiffAt ℝ 1 g p)
    (h0 : ∀ᶠ x in 𝓝 p, grad F (x,g x) = 0) :
    ContDiffAt ℝ 2 (fun x => F (x,g x)) p := by
  let J := fun x => (fderiv ℝ F (x,g x)).comp (ContinuousLinearMap.inl ℝ X Y)
  have he : ContDiffAt ℝ 1 (fun x => (x,g x)) p := contDiffAt_id.prodMk hg
  have hJ : ContDiffAt ℝ 1 J p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).comp p he).clm_comp contDiffAt_const
  have hd : ∀ᶠ x in 𝓝 p, HasFDerivAt (fun u => F (u,g u)) (J x) x := by
    filter_upwards [he.continuousAt.eventually (hf.eventually (by norm_num)),
      hg.eventually (by norm_num),h0] with x hfx hgx hx
    exact envelope_derivative F g x (hfx.differentiableAt (by norm_num))
      (hgx.differentiableAt le_rfl) hx
  have h : ContDiffAt ℝ ((↑(1:ℕ)) + 1) (fun x => F (x,g x)) p :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨J,⟨_,hd,fun _ hx => hx⟩,by simpa using hJ⟩
  simpa using h

end OSG.ChainPoly
