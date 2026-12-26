import OSGFull.SlotBeta
open Set Filter OSG.Train OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Boxes I} {L : I → Camera × Z → ℝ} {A : I → ℝ}
  {W : Set Z} {F : Pose I → ℝ}

theorem saddle (hs : Windows S) (hl : Latent F S W L) {p x : Pose I} {z : Z}
    (hx : x ∈ interior (box S)) (hm : IsMinOn (penalty A p-F) (box S) x)
    (hf : DifferentiableAt ℝ F x) (hz : z ∈ W) (he : F x = total L (x,z))
    (hp : Positive (frozenCost (total L) A (p,z)) (box S)) :
    IsMinOn (frozenCost (total L) A (p,z)) (box S) x := by
  let U := penalty A p - F
  let V := frozenCost (total L) A (p,z)
  have hn : box S ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have h₁ : IsLocalMin U x := hm.isLocalMin hn
  have h₂ : IsLocalMin (U-V) x := by
    filter_upwards [hn] with y hy
    have hmaj : F y ≤ total L (y,z) := hl.major y hy z hz
    simp only [U,V,frozenCost,Pi.sub_apply,he]
    linarith
  have hu : DifferentiableAt ℝ U x :=
    ((fixed_smooth A p).differentiable (by simp) _).sub hf
  have hv := (hp _ (interior_subset hx)).1.differentiableAt (by norm_num)
  have hh := h₂.fderiv_eq_zero
  rw [fderiv_sub hu hv,h₁.fderiv_eq_zero,zero_sub,neg_eq_zero] at hh
  exact hp.minimum (box_convex hs) (interior_subset hx) hh

theorem dual_major (hl : Latent F S W L) {p x : Pose I} {z : Z}
    (hx : x ∈ box S) (hm : IsMinOn (penalty A p-F) (box S) x) (hz : z ∈ W)
    {y : Pose I} (hy : y ∈ box S)
    (hg : IsMinOn (frozenCost (total L) A (p,z)) (box S) y) :
    dual F S A p ≤ ∑ i, beta L S A i (p i,z) := by
  rw [dual_value hx hm,beta_sum hy hg]
  have e := isMinOn_iff.mp hg x hx
  simp only [frozenCost,Pi.sub_apply] at e
  have h : F x ≤ total L (x,z) := hl.major x hx z hz
  linarith

theorem dual_latent [FiniteDimensional ℝ Z] {z : Z} {f : Pose I → Z}
    {x : Pose I → Pose I} {g : Pose I × Z → Pose I}
    (hs : Windows S) (hl : Latent F S W L) (hz : W ∈ 𝓝 z)
    (hf : Smooth F 0) (he : ∀ i, Smooth (L i) (0,z))
    (hc : ContinuousAt f 0) (h₀ : f 0=z)
    (hm : ∀ᶠ y in 𝓝 0, F y = total L (y,f y))
    (hx : Response F A S x) (hg : Peak (total L) A S z g)
    (hp : ∀ p, ∀ w ∈ W, Positive (frozenCost (total L) A (p,w)) (box S)) :
    ∃ U ∈ 𝓝 (0:Pose I), ∃ D : Set Z, ∀ T : Boxes I, Windows T → box T ⊆ U →
      Latent (dual F S A) T D (beta L S A) := by
  have hβ : ∀ᶠ b : Pose I × Z in 𝓝 (0,z),
      ∀ i, ContDiffAt ℝ ∞ (beta L S A i) (b.1 i,b.2) := by
    rw [eventually_all]
    intro i
    have hcont : Continuous (fun b : Pose I × Z => (b.1 i,b.2)) := by fun_prop
    exact (hcont.tendsto (0,z)).eventually (beta_smooth hg he i)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hg.optimum.and hβ)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV hz)
  let D := Metric.closedBall z r
  have hD : D ∈ 𝓝 z := Metric.closedBall_mem_nhds z hr
  have hDV : D ⊆ V := hr'.trans inter_subset_left
  have hDW : D ⊆ W := hr'.trans inter_subset_right
  have hxt := hx.2.1.atPoint.continuousAt.tendsto
  rw [hx.1] at hxt
  have hft := hc.tendsto
  rw [h₀] at hft
  let P := fun p => p ∈ U ∧ x p ∈ interior (box S) ∧ IsMinOn (penalty A p-F) (box S) (x p) ∧
    DifferentiableAt ℝ F (x p) ∧ F (x p) = total L (x p,f (x p)) ∧ f (x p) ∈ interior D
  have hP : ∀ᶠ p in 𝓝 (0:Pose I), P p := by
    filter_upwards [hU,hx.2.2,hxt.eventually hf,hxt.eventually hm,
      hxt (hft (interior_mem_nhds.mpr hD))] with p hu h₁ h₂ h₃ h₄
    exact ⟨hu,h₁.1,h₁.2,h₂.differentiableAt (by simp),h₃,h₄⟩
  refine ⟨{p | P p},hP,D,fun T _ hT => ?_⟩
  by_cases ht : (box T).Nonempty
  · refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,⟨z,mem_of_mem_nhds hD⟩,?_,?_,?_⟩
    · classical
      rintro i ⟨v,w⟩ ⟨hv,hw⟩
      obtain ⟨p,hp'⟩ := ht
      let q := Function.update p i v
      have hq : q ∈ box T := by
        intro j
        by_cases h : j=i
        · subst j;simpa [q] using hv
        · simpa [q,h] using hp' j
      have hb := (hUV (show (q,w) ∈ U ×ˢ V from ⟨(hT hq).1,hDV hw⟩)).2 i
      simpa [q] using hb.of_le two_le
    · intro p h w hw
      have ht' := hT h
      have hv := (hUV (show (p,w) ∈ U ×ˢ V from ⟨ht'.1,hDV hw⟩)).1
      exact dual_major hl (interior_subset ht'.2.1) ht'.2.2.1 (hDW hw)
        (interior_subset hv.1) hv.2
    · intro p h
      obtain ⟨_,hi,hj,hd,eq,hm'⟩ := hT h
      have hw := hDW (interior_subset hm')
      have hb := saddle hs hl hi hj hd hw eq (hp p _ hw)
      refine ⟨_,hm',?_⟩
      rw [dual_value (interior_subset hi) hj,beta_sum (interior_subset hi) hb,eq]
  · exact False.elim (ht (box_nonempty (by assumption)))

end OSG.Slot
