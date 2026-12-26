import OSGFull.ExposureCriterion
import OSGFull.ProbeBlock
open ObsGeom OSG.Contact OSG.Probe
noncomputable section
namespace OSG.Exposure
variable {C P : Type} [Fintype C] [Fintype P]

theorem finite_tests : probes C P := by
  intro s hs n v
  exact ⟨Fin n × ProbeEdge C P,Fin n × Bool,Fin n × AuxPoint C,
    inferInstance,inferInstance,inferInstance,probeCam n,probePoint n,probeData hs n v,
    fun u hu a => block_iff hs n v u hu a⟩

/-- Both minimality equivalences for arbitrary finite input graphs,
    quantifying over all finite observation continuations. Values use
    strict cuts, which also distinguish infeasibility. -/
theorem minimality {E H Q E' H' Q' : Type} [Fintype E] [Fintype E']
    (c : E → C ⊕ H) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ)
    (c' : E' → C ⊕ H') (p' : E' → P ⊕ Q') (y' : E' → Fin 2 → ℝ) :
    full (data (region c p y)) (data (region c' p' y')) :=
  graph_criterion finite_tests (region_physical c p y) (region_physical c' p' y')

end OSG.Exposure
