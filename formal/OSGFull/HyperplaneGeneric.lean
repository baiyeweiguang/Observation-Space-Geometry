import OSGFull.HyperplaneDirect
import OSGFull.HyperplaneDimension
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [Fintype I] [FiniteDimensional ℝ V]

theorem least_of_stable (U : I → Submodule ℝ V) (x : Form V)
    (hn : ∀ i, ∃ v ∈ U i, x v = 1) (hr : ∀ f, Stable (group U f) x) :
    IsLeast (Set.range (price U)) (finrank ℝ (slices U x)) := by
  choose u hu hx using hn
  obtain ⟨f,he,hg,hq⟩ := good_group U x u hu hx
  refine ⟨⟨f,tight U x u hu hx f he (direct (group U f) x u hg hx hq (hr f))⟩,?_⟩
  rintro _ ⟨g,rfl⟩
  exact upper U x u hu hx g

theorem generic (U : I → Submodule ℝ V) (hu : ∀ i, U i ≠ ⊥) :
    ∃ Ω : Set (Form V), IsOpen Ω ∧ Dense Ω ∧ ∀ x ∈ Ω,
      IsLeast (Set.range (price U)) (finrank ℝ (slices U x)) := by
  obtain ⟨Ω,ho,hd,h⟩ := generic_both U hu
  exact ⟨Ω,ho,hd,fun x hx => least_of_stable U x (h x hx).1 (h x hx).2⟩

end OSG.Hyperplane
