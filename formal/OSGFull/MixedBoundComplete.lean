import OSGFull.MixedBoundCounts
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


def Conclusion (K : X × Y → ℝ) (a : X × Y) (r : ℕ) (S : Set X) (T : Set Y) : Prop :=
  (∃ (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r)
      (R : ℝ), 0 < R ∧ Representation K a U V z S T (closedBall 0 R)) ∧
  Counts K r S T ∧ (r = 0 → ∀ majorant, IsLeast (feasible K S T 0 majorant) 1)

theorem normal_count [FiniteDimensional ℝ Y] (K : X × Y → ℝ) (a : X × Y) (r : ℕ)
    (hk : Smooth K a) (hr : r ≤ order K a)
    (h : ∃ U V z, Stationary (r := r) K a U V z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S T, IsCompact S → IsCompact T → S ∈ 𝓝 a.1 → T ∈ 𝓝 a.2 →
      S ⊆ closedBall a.1 ρ → T ⊆ closedBall a.2 ρ → Conclusion K a r S T := by
  obtain ⟨U,V,z,hz⟩ := h
  obtain ⟨ρ,R,hρ,hR,rep⟩ := representation K a U V z hz
  refine ⟨ρ,hρ,?_⟩
  intro S T hs ht ha hb hS hT
  have hm := rep S T hS hT
  exact ⟨⟨U,V,z,R,hR,hm⟩,
    counts_of_representation K a U V z S T _ hs ht (isCompact_closedBall _ _)
      ⟨0,mem_closedBall_self hR.le⟩ (convex_closedBall _ _) ha hb hk hr hm,
    exact_of_zero K a U V z S T _ (mem_of_mem_nhds ha) (mem_of_mem_nhds hb) hm⟩

end OSG.Normal
