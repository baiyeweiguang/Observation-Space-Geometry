import OSGFull.ExposureMinimal
import OSGFull.ProbeGauge
noncomputable section
open Filter Set ObsGeom OSG.Contact OSG.Probe
open scoped Topology
namespace OSG.Exposure
variable {C P A B Z : Type} [Fintype C] [Fintype P]

/-- Regions are defined on the open frame chart. Their private
    witnesses transform with the world-frame similarity. -/
structure Physical (G : Boundary C P → A → ℝ → Prop) : Prop where
  chart : ∀ u z a, G u z a → Chart u
  transport : preserved Gauge G

def coincides (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ s, Calibrated s → ∀ t, s ∈ bmResponse G t ↔ s ∈ bmResponse D t

omit [Fintype C] [Fintype P] in
theorem normal {u : Boundary C P} (hu : Chart u) : Gauge u (rectify u) := by
  have h := hu.calibrated.gauge
  obtain ⟨_,k,A,d,hk,ha,he⟩ := h
  exact ⟨hu,k,A,d,hk,ha,by rwa [hu.calibrated.rectify_eq] at he⟩

omit [Fintype C] [Fintype P] in
theorem coincides.symm {G : Boundary C P → A → ℝ → Prop} {D : Boundary C P → B → ℝ → Prop}
    (h : coincides G D) : coincides D G := fun s hs t => (h s hs t).symm

theorem comparison {G : Boundary C P → A → ℝ → Prop} {D : Boundary C P → B → ℝ → Prop}
    (g : Physical G) (h : coincides G D) (F : Boundary C P → Z → ℝ → Prop)
    (hp : ∀ u z b, F u z b → Chart u → ∃ w, F (rectify u) w b)
    (ho : ∀ t, IsOpen (boSub F t)) (t : ℝ) (ht : bmQuery G F t) : bmQuery D F t := by
  obtain ⟨a,b,hab,u,⟨x,c,hx,hc⟩,⟨z,d,hz,hd⟩⟩ := (bm_strict G F t).mp ht
  have hu := g.chart u x c hx
  obtain ⟨y,hy⟩ := g.transport _ _ (normal hu) _ _ hx
  obtain ⟨w,hw⟩ := hp u z d hz hu
  obtain ⟨e,he,hs⟩ := (h _ hu.calibrated a).mp (attained_le hy hc)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff.mp hs (boSub F b) (ho b) ⟨w,d,hw,hd⟩
  exact (bm_strict D F t).mpr ⟨e,b,by linarith,v,hv',hv⟩

theorem equivalent {G : Boundary C P → A → ℝ → Prop} {D : Boundary C P → B → ℝ → Prop}
    (g : Physical G) (d : Physical D) (h : coincides G D) (F : Boundary C P → Z → ℝ → Prop)
    (hp : ∀ u z b, F u z b → Chart u → ∃ w, F (rectify u) w b)
    (ho : ∀ t, IsOpen (boSub F t)) : bmQuery G F = bmQuery D F := by
  funext t
  exact propext ⟨comparison g h F hp ho t,comparison d h.symm F hp ho t⟩

theorem supported {G : Boundary C P → A → ℝ → Prop} {D : Boundary C P → B → ℝ → Prop}
    (d : Physical D) (h : coincides G D) {s : Boundary C P} (hs : Calibrated s)
    {q : Boundary C P → ℝ} (hq : ∀ᶠ u in 𝓝 s, u ∉ boLower (boSub G) (q u)) :
    ∀ᶠ u in 𝓝 s, ∀ z a, D u z a → (q ∘ rectify) u ≤ a := by
  have hr := hs.chart.analytic.continuousAt.tendsto
  rw [hs.rectify_eq] at hr
  filter_upwards [hr.eventually hq] with u hu z a hz
  have hc := d.chart u z a hz
  obtain ⟨w,hw⟩ := d.transport _ _ (normal hc) _ _ hz
  exact le_of_not_gt fun he => hu ((h _ hc.calibrated _).mpr (attained_le hw he))

end OSG.Exposure
