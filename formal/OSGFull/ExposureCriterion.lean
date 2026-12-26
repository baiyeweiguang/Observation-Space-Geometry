import OSGFull.ExposureGraphs
open ObsGeom OSG.Contact OSG.Probe
noncomputable section
namespace OSG.Exposure

variable {C P A B : Type} [Fintype C] [Fintype P]
    {G : Region (Boundary C P) A} {D : Region (Boundary C P) B}

def probes (C P : Type) [Fintype C] [Fintype P] :=
  ∀ {s : Boundary C P} (hs : Calibrated s) (n : ℕ) (v : Index C P → ℝ),
    representable ((exposure hs).block n v)

theorem queries_of_graphs (hr : probes C P) (g : Physical (data G)) (d : Physical (data D))
    (h : allValues (data G) (data D)) :
    queries (fun {_} hs => exposure hs) (data G) (data D) := by
  intro s hs n v
  obtain ⟨E,H,Q,_,_,_,c,p,y,he⟩ := hr hs n v
  rw [equal_query g he,equal_query d he]
  exact h E H Q c p y

theorem attainment_of_graphs (hr : probes C P) (g : Physical (data G)) (d : Physical (data D))
    (h : allAttain (data G) (data D)) :
    attained (fun {_} hs => exposure hs) (data G) (data D) := by
  intro s hs n v
  obtain ⟨E,H,Q,_,_,_,c,p,y,he⟩ := hr hs n v
  rw [equal_winners g he,equal_winners d he]
  exact h E H Q c p y

theorem value_criterion (hr : probes C P) (g : Physical (data G)) (d : Physical (data D)) :
    allValues (data G) (data D) ↔ coincides (data G) (data D) := by
  constructor
  · intro h
    exact get_values _ g d (queries_of_graphs hr g d h)
  intro he E H Q _ _ _ c p y
  exact equivalent g d he _ (fun u z b hz hu =>
    (region_physical c p y).transport _ _ (normal hu) z b hz) (open_cost _)

theorem pair_criterion (hr : probes C P) (g : Physical (data G)) (d : Physical (data D)) :
    allValues (data G) (data D) ∧ allAttain (data G) (data D) ↔
    coincides (data G) (data D) ∧ sameContact (data G) (data D) := by
  classical
  constructor
  · rintro ⟨hv,ha⟩
    exact ⟨(value_criterion hr g d).mp hv,get_contacts _ g d
      (queries_of_graphs hr g d hv) (attainment_of_graphs hr g d ha)⟩
  rintro ⟨h,ht⟩
  refine ⟨(value_criterion hr g d).mpr h,?_⟩
  intro E H Q _ _ _ c p y
  exact (determined g d h ht _ (region_physical c p y)).2.1

def full (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  (allValues G D ↔ coincides G D) ∧
  (allValues G D ∧ allAttain G D ↔ coincides G D ∧ sameContact G D) ∧
  (coincides G D → sameContact G D →
    ∀ (E H Q : Type) [Fintype E] [Fintype H] [Fintype Q]
      (c : E → C ⊕ H) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ) (s : Boundary C P),
      Calibrated s →
      (s ∈ bmWinners G (data (region c p y)) ↔ s ∈ bmWinners D (data (region c p y))))

theorem graph_criterion (hr : probes C P) (g : Physical (data G)) (d : Physical (data D)) :
    full (data G) (data D) := by
  refine ⟨value_criterion hr g d,pair_criterion hr g d,?_⟩
  intro h ht E H Q _ _ _ c p y
  exact (determined g d h ht _ (region_physical c p y)).2.2

end OSG.Exposure
