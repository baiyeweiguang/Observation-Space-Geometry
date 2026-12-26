import OSGFull.ExposureTest
noncomputable section
open Matrix Filter Set ObsGeom OSG.Contact
open scoped Topology
namespace OSG.Exposure
variable {I X S Z A B : Type} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  {R : S → S → Prop} {s : S} (P : Test I X S Z R s)

theorem Test.read (G : S → A → ℝ → Prop) (ha : preserved R G)
    (hn : ∀ u z a, G u z a → 0 ≤ a) (t : ℝ) :
    s ∈ bmResponse G t ↔ ∃ b, b < t ∧ ∀ n, bmQuery G (P.block n 0) b := by
  simp only [bm_strict]
  refine bo_probes G s (fun n e => boSub (P.block n 0) e) ?_ ?_ ?_ hn ?_ t
  · intro n e he
    refine ⟨P.strict _ _ _,fun _ => P.ref,0,⟨fun _ => P.valid,?_⟩,he⟩
    simp [biased,P.zero,sqerr]
  · intro U ho hs b
    obtain ⟨n,h⟩ := P.focus U ho hs b
    refine ⟨n,fun u hu => ?_⟩
    obtain ⟨w,hw,hr⟩ := h u hu
    refine ⟨w,hw,?_⟩
    rintro a ⟨z,c,hz,hc⟩
    obtain ⟨z',hz'⟩ := ha u w hr z c hz
    exact ⟨z',c,hz',hc⟩
  · rintro n e u ⟨z,a,⟨_,rfl⟩,h⟩
    exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
      (sq_nonneg _).trans (sqbound _)) h
  · rintro m a b h u ⟨z,c,hz,hc⟩
    exact ⟨z,c,hz,hc.trans h⟩

def accepts (G : S → A → ℝ → Prop) (u : S) (a : ℝ) := ∃ z, G u z a


theorem Test.support (G : S → A → ℝ → Prop) (ha : preserved R G)
    (D : S → B → ℝ → Prop) (hb : preserved R D)
    (eq : bmResponse G = bmResponse D) (q : S → ℝ)
    (h : ∀ᶠ u in 𝓝 s, u ∉ boLower (boSub G) (q u)) :
    converges P.H (fun y : S × Z => P.obs y.1 y.2) (q ∘ P.readout)
      (fun y a => P.fit y.1 y.2 ∧ (accepts G y.1 a ∨ accepts D y.1 a))
      (fun y _ => R y.1 s) := by
  intro y a ht hz
  obtain ⟨x,hx,he⟩ := P.gauge _ _ (fun n => (ht n).1) hz
  have hq := P.smooth.continuousAt.tendsto.comp hx
  rw [P.base] at hq
  refine ⟨x,hx,?_⟩
  filter_upwards [he,hq.eventually h] with i hi hni
  refine ⟨hi.1,?_,fun hx0 _ => by simpa [hx0,P.base] using hi.2⟩
  apply le_of_not_gt
  intro hlt
  rcases (ht i).2 with ⟨z,hz'⟩|⟨z,hz'⟩
  · obtain ⟨z',hz''⟩ := ha _ _ hi.2 _ _ hz'
    exact hni (attained_le hz'' hlt)
  · obtain ⟨z',hz''⟩ := hb _ _ hi.2 _ _ hz'
    apply hni
    change P.readout (x i) ∈ bmResponse G (q (P.readout (x i)))
    rw [eq]
    exact attained_le hz'' hlt

end OSG.Exposure
