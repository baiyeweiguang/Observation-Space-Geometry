import OSGFull.NormalRetraction
open Filter Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem level {F : X → Y} {H : X → Z} {r : X → X} {a : X} {c : Y}
    (hf : DifferentiableAt ℝ F (r a)) (hh : DifferentiableAt ℝ H (r a))
    (hr : DifferentiableAt ℝ r a) (he : ∀ᶠ x in 𝓝 a, F (r x) = c)
    (hk : ∀ u, fderiv ℝ F (r a) u = 0 → fderiv ℝ H (r a) u = 0) :
    HasFDerivAt (H ∘ r) (0 : X →L[ℝ] Z) a := by
  have h := (hf.hasFDerivAt.comp a hr.hasFDerivAt).unique
    ((hasFDerivAt_const c a (𝕜 := ℝ)).congr_of_eventuallyEq he)
  have hz : (fderiv ℝ H (r a)).comp (fderiv ℝ r a) = 0 :=
    ContinuousLinearMap.ext fun u => hk _ (DFunLike.congr_fun h u)
  rw [← hz]
  exact hh.hasFDerivAt.comp a hr.hasFDerivAt

omit [NormedSpace ℝ Y] in
theorem constant {A : X → Y → Z} {a : X} {b : Y}
    (h : ∀ᶠ w : X × Y in 𝓝 (a,b),
      HasFDerivAt (fun x => A x w.2) (0 : X →L[ℝ] Z) w.1) :
    ∀ᶠ w : X × Y in 𝓝 (a,b), A w.1 w.2 = A a w.2 := by
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [mem_nhds_prod_iff.mpr
    ⟨ball a r,ball_mem_nhds _ hr,V,hv,subset_rfl⟩] with w hw
  have ht : ∀ x ∈ ball a r, HasFDerivAt (fun x => A x w.2) (0 : X →L[ℝ] Z) x :=
    fun x hx => he (show (x,w.2) ∈ U ×ˢ V from ⟨hs hx,hw.2⟩)
  exact (convex_ball a r).is_const_of_fderivWithin_eq_zero
    (fun x hx => (ht x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [fderivWithin_of_isOpen isOpen_ball hx,(ht _ hx).fderiv])
    hw.1 (mem_ball_self hr)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem fiber {F : X → Y} {H : X → Z} {a : X}
    (hf : Smooth F a) (hh : Smooth H a) (L : Y →L[ℝ] X)
    (hi : Function.Injective ((fderiv ℝ F a).comp L))
    (hk : ∀ᶠ x in 𝓝 a, ∀ u, fderiv ℝ F x u = 0 → fderiv ℝ H x u = 0) :
    ∃ q : Y → Y, q (F a) = 0 ∧ Smooth q (F a) ∧
      (∀ᶠ y in 𝓝 (F a), F (a + L (q y)) = y) ∧
      ∀ᶠ x in 𝓝 a, H x = H (a + L (q (F x))) := by
  obtain ⟨q,hq,hs,hl,hr⟩ := retraction hf L hi
  let R := fun x y => x + L (q (x,y))
  have ht : Tendsto (fun w : X × Y => R w.1 w.2) (𝓝 (a,F a)) (𝓝 a) := by
    have h := (continuous_fst.continuousAt (x := (a,F a))).add
      (L.continuous.continuousAt.comp hs.atPoint.continuousAt)
    simpa [R,hq,Function.comp_def] using h.tendsto
  have hconst : ∀ᶠ w : X × Y in 𝓝 (a,F a),
      H (R w.1 w.2) = H (R a w.2) := by
    apply constant (A := fun x y => H (R x y))
    filter_upwards [ht.eventually hf,ht.eventually hh,ht.eventually hk,hs,hr.eventually_nhds]
      with w hw hw' hk' hqw hv
    have hp : ContDiffAt ℝ ∞ (fun x => (x,w.2)) w.1 := by fun_prop
    have hq' := hqw.comp (f := fun x => (x,w.2)) w.1 hp
    have he := hp.continuousAt.tendsto.eventually hv
    exact level (r := fun x => R x w.2) (c := w.2)
      (hw.differentiableAt (by simp)) (hw'.differentiableAt (by simp))
      ((contDiffAt_id.add (L.contDiff.contDiffAt.comp _ hq')).differentiableAt (by simp)) he hk'
  have ha : Tendsto (fun y => (a,y)) (𝓝 (F a)) (𝓝 (a,F a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨fun y => q (a,y),hq,?_,ha.eventually hr,?_⟩
  · exact (ha.eventually hs).mono fun y hy => hy.comp (f := fun t => (a,t)) y (by fun_prop)
  · have hx : Tendsto (fun x => (x,F x)) (𝓝 a) (𝓝 (a,F a)) :=
      tendsto_id.prodMk_nhds hf.atPoint.continuousAt.tendsto
    filter_upwards [hl,hx.eventually hconst] with x hh' hg
    change H (R x (F x)) = H (R a (F x)) at hg
    simpa [R,hh'] using hg

end OSG.Normal
