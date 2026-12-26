import OSGFull.ProbePack
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type} [Fintype C] [Fintype P] {s : Boundary C P}

theorem probe_sum (f : Index C P → ℝ) :
    (∑ e : ProbeEdge C P, ∑ k, f (probeIndex e k)) = ∑ i, f i := by
  simp only [ProbeEdge,Index,Fintype.sum_sum_type,Fintype.sum_prod_type,probeIndex]

/-- The same biased two-component pixel is supplied to each copy. -/
def probeData (hs : Calibrated s) (n : ℕ) (v : Index C P → ℝ)
    (e : Fin n × ProbeEdge C P) (k : Fin 2) : ℝ :=
  pixels (baselineData hs) (probeIndex e.2 k) + (n : ℝ)⁻¹ * v (probeIndex e.2 k)

theorem packed_cost (hs : Calibrated s) (n : ℕ) (v : Index C P → ℝ)
    (z : Fin n → Private C P) (u : Boundary C P) :
    graphCost (probeCam n) (probePoint n) (probeData hs n v) (pack z) u =
      ∑ r, Exposure.biased n v (residual (baselineData hs) u (z r)) := by
  unfold graphCost
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  unfold Exposure.biased Exposure.sqerr dotProduct
  rw [← probe_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro k _
  rw [graph_sensor,sensor_pixel]
  simp only [probeData,residual,recorded,placed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_add_eq_sub_sub,pow_two]

theorem pack_data (hs : Calibrated s) (n : ℕ) (v : Index C P → ℝ)
    (u : Boundary C P) (hu : Chart u) (z : Fin n → Private C P) (a : ℝ) :
    (exposure hs).block n v u z a ↔
      Contact.data (region (probeCam n) (probePoint n) (probeData hs n v)) u (pack z) a := by
  change ((∀ r, permitted u (z r)) ∧
      a = ∑ r, Exposure.biased n v (residual (baselineData hs) u (z r))) ↔
    (feasible (probeCam n) (probePoint n) (pack z) u ∧
      graphCost (probeCam n) (probePoint n) (probeData hs n v) (pack z) u = a)
  rw [packed_legal hu,packed_cost,eq_comm (a := a)]

/-- Encoding a block as a genuine finite calibrated graph preserves
    the entire set of attained costs, including when n is zero. -/
theorem block_iff (hs : Calibrated s) (n : ℕ) (v : Index C P → ℝ)
    (u : Boundary C P) (hu : Chart u) (a : ℝ) :
    (∃ z, (exposure hs).block n v u z a) ↔
      ∃ w, Contact.data (region (probeCam n) (probePoint n) (probeData hs n v)) u w a := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨pack z,(pack_data hs n v u hu z a).mp hz⟩
  · rintro ⟨w,hw⟩
    refine ⟨unpack w,(pack_data hs n v u hu _ a).mpr ?_⟩
    rw [pack_unpack]
    exact hw

end OSG.Probe
