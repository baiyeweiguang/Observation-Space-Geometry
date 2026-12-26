import OSGFull.ExposureTransport
noncomputable section
open Matrix Filter Set ObsGeom OSG.Contact
open scoped Topology
namespace OSG.Exposure
variable {I X S Z A B : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {R : S → S → Prop} {s : S} (P : Test I X S Z R s)

theorem Test.force (G : S → A → ℝ → Prop) (ha : preserved R G)
    (D : S → B → ℝ → Prop) (hb : preserved R D)
    (nn : ∀ u z a, G u z a → 0 ≤ a) (nd : ∀ u z a, D u z a → 0 ≤ a)
    (hs : R s s) (q : S → ℝ) (hq : ContDiffAt ℝ 2 q s) (w : A) (hw : G s w (q s))
    (hl : ∀ᶠ u in 𝓝 s, ∀ z a, G u z a → q u ≤ a)
    (hl' : ∀ᶠ u in 𝓝 s, ∀ z a, D u z a → q u ≤ a) :
    ∃ n v, (bmWinners G (P.block n v)).Nonempty ∧
      ((bmQuery G (P.block n v) = bmQuery D (P.block n v)) →
        (bmWinners D (P.block n v)).Nonempty → touch D s) := by
  have hv : converges P.H (fun y : S × Z => P.obs y.1 y.2) (q ∘ P.readout)
      (fun y a => P.fit y.1 y.2 ∧ (accepts G y.1 a ∨ accepts D y.1 a))
      (fun y _ => R y.1 s) := by
    intro y a ht hz
    obtain ⟨x,hx,he⟩ := P.gauge _ _ (fun n => (ht n).1) hz
    have hr := P.smooth.continuousAt.tendsto.comp hx
    rw [P.base] at hr
    refine ⟨x,hx,?_⟩
    filter_upwards [he,hr.eventually hl,hr.eventually hl'] with i hi hm hn
    refine ⟨hi.1,?_,fun hx0 _ => by simpa [hx0,P.base] using hi.2⟩
    rcases (ht i).2 with ⟨z,hz'⟩|⟨z,hz'⟩
    · obtain ⟨z',hz''⟩ := ha _ _ hi.2 _ _ hz'
      exact hm _ _ hz''
    · obtain ⟨z',hz''⟩ := hb _ _ hi.2 _ _ hz'
      exact hn _ _ hz''
  have hq' : ContDiffAt ℝ 2 (q ∘ P.readout) 0 :=
    ContDiffAt.comp 0 (by rw [P.base]; exact hq) P.smooth
  have hnn : ∀ y : S × Z, ∀ a, P.fit y.1 y.2 ∧ (accepts G y.1 a ∨ accepts D y.1 a) →
      0 ≤ a := by
    rintro y a ⟨_,⟨z,hz⟩|⟨z,hz⟩⟩
    · exact nn _ _ _ hz
    · exact nd _ _ _ hz
  obtain ⟨v,hv⟩ := expose P.H _ P.regular P.centered P.immersive hq' _ _ _
    hnn hv
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and hv).exists
  simp only [Function.comp_apply,P.base] at h
  let b := q s + sqerr v/n
  have hh := h (fun _ => (s,P.ref)) (q s) (fun _ => ⟨P.valid,Or.inl ⟨w,hw⟩⟩)
  have he' := (hh.2).mpr ⟨rfl,fun _ => ⟨hs,P.zero⟩⟩
  have hfit : bcProd G (P.block n v) s (w,fun _ => P.ref) b :=
      ⟨_,_,hw,⟨fun _ => P.valid,rfl⟩,he'.symm⟩
  refine ⟨n,v,⟨s,(w,fun _ => P.ref),b,hfit,?_⟩,?_⟩
  · rintro u z a ⟨f,g,hf,⟨ht,rfl⟩,rfl⟩
    exact (h (fun i => (u,z.2 i)) f (fun i => ⟨ht i,Or.inl ⟨z.1,hf⟩⟩)).1
  · rintro hquery ⟨u,z,a,⟨f,g,hf,⟨ht,rfl⟩,rfl⟩,hmin⟩
    have hcmp := h (fun i => (u,z.2 i)) f (fun i => ⟨ht i,Or.inr ⟨z.1,hf⟩⟩)
    have heq := hcmp.1.eq_or_lt
    rcases heq with heq | hlt
    · obtain ⟨hfq,hr⟩ := hcmp.2.mp heq
      obtain ⟨z',h'⟩ := hb u s (hr ⟨0,hn⟩).1 z.1 f hf
      subst f
      obtain ⟨V,hV,ho,hv'⟩ := mem_nhds_iff.mp hl'
      exact ⟨z',q,V,hq,ho,hv',h',fun _ hu => hV hu⟩
    · have ht' : bmQuery G (P.block n v) (f + ∑ i, biased n v (P.obs u (z.2 i))) :=
        ⟨s,_,b,hfit,hlt⟩
      rw [hquery] at ht'
      obtain ⟨u',z',a',ha',hlt'⟩ := ht'
      exact False.elim ((hmin _ _ _ ha').not_gt hlt')

end OSG.Exposure
