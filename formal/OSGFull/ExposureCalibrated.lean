import OSGFull.ExposureEquiv
noncomputable section
open Filter Set ObsGeom OSG.Contact OSG.Probe
open scoped Topology
namespace OSG.Exposure
variable {C P A B Z I X : Type} [Fintype C] [Fintype P] [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : Region (Boundary C P) A} {D : Region (Boundary C P) B}
  (T : ∀ {s : Boundary C P}, Calibrated s → Test I X (Boundary C P) Z Gauge s)

def queries (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ {s} (hs : Calibrated s) n v,
    bmQuery G ((T hs).block n v) = bmQuery D ((T hs).block n v)

def attained (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ {s} (hs : Calibrated s) n v,
    (bmWinners G ((T hs).block n v)).Nonempty ↔ (bmWinners D ((T hs).block n v)).Nonempty

theorem get_values (g : Physical (data G)) (d : Physical (data D))
    (hq : queries T (data G) (data D)) : coincides (data G) (data D) := by
  intro s hs t
  rw [(T hs).read _ g.transport (positive G),(T hs).read _ d.transport (positive D)]
  simp only [fun n => hq hs n 0]

variable [FiniteDimensional ℝ X] [DecidableEq I]

theorem implication (g : Physical (data G)) (d : Physical (data D))
    (hq : queries T (data G) (data D)) (ha : attained T (data G) (data D))
    {s : Boundary C P} (hs : Calibrated s) (ht : touch (data G) s) : touch (data D) s := by
  have eq := get_values T g d hq
  obtain ⟨⟨q,hq',hv,hl⟩,w,c,hw,hc⟩ := (contact_value _ _).mp ht
  have he := unique_value hc hv
  subst c
  have hreg : ContDiffAt ℝ 2 (q ∘ rectify) s := by
    refine ContDiffAt.comp s ?_ (hs.chart.analytic.of_le (by simp))
    rw [hs.rectify_eq]
    exact hq'
  have hm : data G s w ((q ∘ rectify) s) := by simpa only [Function.comp_apply,hs.rectify_eq]
  obtain ⟨n,v,hit,force⟩ := (T hs).force (data G) g.transport (data D) d.transport
    (positive G) (positive D) hs.gauge _ hreg w hm
    (supported g (fun _ _ _ => Iff.rfl) hs hl) (supported d eq hs hl)
  exact force (hq hs n v) ((ha hs n v).mp hit)

theorem get_contacts (g : Physical (data G)) (d : Physical (data D))
    (hq : queries T (data G) (data D)) (ha : attained T (data G) (data D)) :
    sameContact (data G) (data D) :=
  fun _ hs => ⟨implication T g d hq ha hs,implication T d g
    (fun {_} hu n v => (hq hu n v).symm) (fun {_} hu n v => (ha hu n v).symm) hs⟩

end OSG.Exposure
