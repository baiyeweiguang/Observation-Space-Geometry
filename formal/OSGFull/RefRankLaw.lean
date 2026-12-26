import OSGFull.RefRankObservation
import OSGFull.RefRankPerturb
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable [DecidableEq K] [DecidableEq P]

/-- Simultaneously for every nontrivial cut and every order, for the
positive-depth infimum and the support cost on all smaller slope boxes.
The only numerical premise is the camera count. -/
theorem complete_observation_law (hK : 3 ≤ Fintype.card K) :
    Generic (fun s : Scene K P => visible s → ObservationLaw s) := by
  by_cases hn : Fintype.card P ≤ 2
  · have h := (reference (K := K) (P := P) hK).and (perturb hK hn)
    apply h.mono
    intro s hs hv
    exact observation hK hv hs.1 (witnesses hv hs.1 (fun _ => hs.2 hv hs.1))
  exact observation_large hK (by omega)

theorem visible_law (hK : 3 ≤ Fintype.card K)
    (V : Set (Scene K P)) (ho : IsOpen V) (hv : (V ∩ {s | visible s}).Nonempty) :
    ∃ s ∈ V, visible s ∧ ∀ᶠ t in 𝓝 s, visible t ∧ law t ∧ ObservationLaw t := by
  have hh := (proposition (K := K) (P := P) hK).and (complete_observation_law hK)
  obtain ⟨s,hs,ht⟩ := hh.in_open (ho.inter visible_open) hv
  refine ⟨s,hs.1,hs.2,?_⟩
  filter_upwards [visible_open.mem_nhds hs.2,ht] with t h h'
  exact ⟨h,h'.1.2 h,h'.2 h⟩

end OSG.RefRank
