import OSGFull.RefRankSchur
import OSGFull.RefRankProfile
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
    {s : Scene K P}

theorem has_profile (hs : visible s) (he : Exact (orientation s) (sight s)) :
    ∃ z, Profile s z (profile s) := by
  obtain ⟨z,hz,hz',hm⟩ := solution hs he
  exact ⟨z,hz,hz'.atPoint.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),hm.mono fun _ h => h.2⟩

theorem profile_schur (hs : visible s) (he : Exact (orientation s) (sight s)) (A : Cut K) :
    cutMatrix A (profile s) 0 =
      crossBlock (fun i : A.1 => i.val) (fun j : ↥(A.1ᶜ) => j.val)
        (orientation s) (sight s) := by
  obtain ⟨_,h⟩ := has_profile hs he
  exact h.schur hs he A

def law (s : Scene K P) :=
  ∀ A : Cut K, (cutMatrix A (profile s) 0).rank =
    cap (min A.1.card A.1ᶜ.card) (Fintype.card P)

theorem profile_rank (hs : visible s) (he : Exact (orientation s) (sight s)) : law s := by
  obtain ⟨_,h⟩ := has_profile hs he
  exact h.reference_rank hs he

/-- Proposition on the exact-fit rank. The matrix entries are true
    second derivatives of the global infimum of the positive-depth
    reprojection cost. All nonempty bipartitions hold simultaneously. -/
theorem proposition (hK : 3 ≤ Fintype.card K) :
    Generic (fun s : Scene K P =>
      Exact (orientation s) (sight s) ∧ (visible s → law s)) :=
  (reference hK).mono fun _ h => ⟨h,fun hs => profile_rank hs h⟩

theorem proposition_parallel (hK : 3 ≤ Fintype.card K) :
    Generic (fun p : Layout K P => visible (0,p) → law (0,p)) := by
  apply (reference_parallel hK).mono
  intro p he hs
  apply profile_rank hs
  rwa [orientation_zero,sight_zero]

theorem proposition_visible (hK : 3 ≤ Fintype.card K)
    (V : Set (Scene K P)) (ho : IsOpen V) (hv : (V ∩ {s | visible s}).Nonempty) :
    ∃ s ∈ V, visible s ∧ ∀ᶠ t in 𝓝 s, visible t ∧ law t := by
  obtain ⟨s,hs,hv',he⟩ := reference_visible hK V ho hv
  exact ⟨s,hs,hv',he.mono fun _ h => ⟨h.1,profile_rank h.1 h.2.2⟩⟩

end OSG.RefRank
