import OSGFull.ExposureCalibrated
import OSGFull.ProbeTransport
import OSGFull.ProbeExposure
open ObsGeom OSG.Contact OSG.Probe
noncomputable section
namespace OSG.Exposure
variable {C P A B Y Z : Type}
    {G : Boundary C P → A → ℝ → Prop} {D : Boundary C P → B → ℝ → Prop}
    {F : Boundary C P → Y → ℝ → Prop} {L : Boundary C P → Z → ℝ → Prop}

def sameCosts (F : Boundary C P → Y → ℝ → Prop) (L : Boundary C P → Z → ℝ → Prop) :=
  ∀ u, Chart u → ∀ a, (∃ z, F u z a) ↔ ∃ w, L u w a

theorem joint (g : Physical G) (hm : sameCosts F L) (s : Boundary C P) (a : ℝ) :
    (∃ w, bcProd G F s w a) ↔ ∃ w, bcProd G L s w a := by
  constructor
  · rintro ⟨w,b,c,hb,hc,rfl⟩
    obtain ⟨v,hv⟩ := (hm _ (g.chart _ _ _ hb) c).mp ⟨_,hc⟩
    exact ⟨(w.1,v),b,c,hb,hv,rfl⟩
  · rintro ⟨w,b,c,hb,hc,rfl⟩
    obtain ⟨v,hv⟩ := (hm _ (g.chart _ _ _ hb) c).mpr ⟨_,hc⟩
    exact ⟨(w.1,v),b,c,hb,hv,rfl⟩

theorem equal_query (g : Physical G) (hm : sameCosts F L) :
    bmQuery G F = bmQuery G L := by
  funext t
  apply propext
  constructor
  · rintro ⟨s,w,a,ha,h⟩
    obtain ⟨v,hv⟩ := (joint g hm s a).mp ⟨w,ha⟩
    exact ⟨s,v,a,hv,h⟩
  · rintro ⟨s,w,a,ha,h⟩
    obtain ⟨v,hv⟩ := (joint g hm s a).mpr ⟨w,ha⟩
    exact ⟨s,v,a,hv,h⟩

theorem equal_winners (g : Physical G) (hm : sameCosts F L) :
    bmWinners G F = bmWinners G L := by
  ext s
  constructor
  · rintro ⟨w,a,ha,h⟩
    obtain ⟨v,hv⟩ := (joint g hm s a).mp ⟨w,ha⟩
    refine ⟨v,a,hv,fun t z c hc => ?_⟩
    obtain ⟨y,hy⟩ := (joint g hm t c).mpr ⟨z,hc⟩
    exact h _ _ _ hy
  · rintro ⟨w,a,ha,h⟩
    obtain ⟨v,hv⟩ := (joint g hm s a).mpr ⟨w,ha⟩
    refine ⟨v,a,hv,fun t z c hc => ?_⟩
    obtain ⟨y,hy⟩ := (joint g hm t c).mp ⟨z,hc⟩
    exact h _ _ _ hy

variable [Fintype C] [Fintype P]
def allValues (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ (E H Q : Type) [Fintype E] [Fintype H] [Fintype Q]
    (c : E → C ⊕ H) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ),
    bmQuery G (data (region c p y)) = bmQuery D (data (region c p y))

def allAttain (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ (E H Q : Type) [Fintype E] [Fintype H] [Fintype Q]
    (c : E → C ⊕ H) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ),
    (bmWinners G (data (region c p y))).Nonempty ↔
    (bmWinners D (data (region c p y))).Nonempty

def representable (F : Boundary C P → Y → ℝ → Prop) :=
  ∃ (E H Q : Type) (_ : Fintype E) (_ : Fintype H) (_ : Fintype Q)
    (c : E → C ⊕ H) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ),
    sameCosts F (data (region c p y))

end OSG.Exposure
