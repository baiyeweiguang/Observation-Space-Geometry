import OSGFull.ProbeLabels
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type} {n : ℕ}

theorem Admissible.ref_proper {a : Camera} {s : World C P} (ha : Admissible a s)
    (b : Bool) : Proper (refAt a s b).1 := by
  cases b
  · exact ha.reference.firstRot
  · exact ha.reference.secondRot

theorem Admissible.depth {a : Camera} {s : World C P} (ha : Admissible a s)
    (e : ProbeEdge C P) : 0 < sensor a s e 2 := by
  rcases e with ⟨j,b⟩ | (⟨i,b,j,d⟩ | ⟨j,b⟩)
  · cases b
    · exact ha.reference.firstDepth j
    · exact ha.reference.secondDepth j
  · cases d
    · exact (ha.attached i b).firstDepth j
    · exact (ha.attached i b).secondDepth j
  · exact ha.front j b

theorem admissible_from_depth {a : Camera} {s : World C P}
    (hc : Calibrated (coords s)) (hr : ∀ b, Proper (refAt a s b).1)
    (hf : ∀ e, 0 < sensor a s e 2) : Admissible a s :=
  ⟨⟨hr false,hr true,fun j => hf (.inl (j,false)),fun j => hf (.inl (j,true))⟩,
    fun i b => ⟨hr b,hc i,fun j => hf (.inr (.inl (i,b,j,false))),
      fun j => hf (.inr (.inl (i,b,j,true)))⟩,
    fun j b => hf (.inr (.inr (j,b)))⟩

theorem pack_calibrated {u : Boundary C P} {z : Fin n → Private C P}
    (h : ∀ i, permitted u (z i)) : Calibrated (pack z) := by
  rintro ⟨r,b⟩
  have hv := (h r).2.ref_proper b
  rw [ref_placed] at hv
  exact hv

theorem packed_legal {u : Boundary C P} (hu : Chart u) (z : Fin n → Private C P) :
    feasible (probeCam n) (probePoint n) (pack z) u ↔ ∀ r, permitted u (z r) := by
  constructor
  · intro h r
    refine ⟨hu,admissible_from_depth hu.calibrated ?_ ?_⟩
    · intro b
      rw [ref_placed]
      exact h.2.1 (r,b)
    · intro e
      have hf := h.2.2 (r,e)
      rw [graph_sensor] at hf
      exact hf
  · intro h
    refine ⟨hu,pack_calibrated h,?_⟩
    rintro ⟨r,e⟩
    rw [graph_sensor]
    exact (h r).2.depth e

end OSG.Probe
