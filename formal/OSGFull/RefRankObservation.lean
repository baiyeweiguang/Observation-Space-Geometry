import OSGFull.RefRankWitnesses
import OSGFull.RefRankLatent
import OSGFull.RefRankTracks
import OSGFull.SlotUpper
import OSGFull.SlotTransfer
import OSGFull.TrainStandard
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable [DecidableEq K] [DecidableEq P]

def ObservationLaw (s : Scene K P) : Prop :=
  ∃ U ∈ 𝓝 (0 : Train.Pose K), ∀ S : Train.Boxes K,
    Train.Windows S → Train.box S ∈ 𝓝 0 → Train.box S ⊆ U →
    (∀ x ∈ Train.box S, physical s x = trackCost s (pack x)) ∧
    Train.Complete (physical s) S (Fintype.card P) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ A : K → ℝ, (∀ i, C ≤ A i) →
      ∃ V ∈ 𝓝 (0 : Train.Pose K), ∀ T : Train.Boxes K,
        Train.Windows T → Train.box T ∈ 𝓝 0 → Train.box T ⊆ V →
        Train.Complete (Slot.dual (physical s) S A) T (Fintype.card P)

set_option maxHeartbeats 450000 in
theorem observation (hK : 3 ≤ Fintype.card K) (hs : visible s)
    (he : Exact (orientation s) (sight s))
    (hr : Train.Witnesses (physical s) (Fintype.card P)) : ObservationLaw s := by
  obtain ⟨U,hU,W,hW,h⟩ := latent hs he
  have ht : Tendsto (pack (K := K)) (𝓝 0) (𝓝 0) := pack_smooth.continuous.tendsto _
  have heq : ∀ᶠ x in 𝓝 0, physical s x = trackCost s (pack x) :=
    ht.eventually (track_identity hs he).symm
  refine ⟨_,inter_mem hU heq,?_⟩
  intro S hS h0 hsub
  obtain ⟨h₂,hl⟩ := h S h0 (hsub.trans inter_subset_left)
  have hm := physical_min hs he
  have hf := physical_smooth hs he
  have hp := Train.complete (physical s) S (Fintype.card P) hK hS h0 h₂ hl (point_dim P) hr
  refine ⟨fun _ hx => (hsub hx).2,hp,?_⟩
  obtain ⟨z,hz,hz',ha⟩ := physical_selection hs he
  rw [← hz] at hW
  have hL (i : K) : Smooth (piece s i) (0,z 0) := by rw [hz]; exact piece_smooth hs i
  obtain ⟨C,hC,hall⟩ := Slot.upper (z := z) (L := piece s) (F := physical s) hS h0 hl hW hf h₂ hm hL hz'.atPoint.continuousAt ha
  refine ⟨C,hC,?_⟩
  intro A hA
  obtain ⟨hd,_,hpos,V,hV,D,hdual⟩ := hall A hA
  have hrd := Train.transfer (G := Slot.dual (physical s) S A) hr (Slot.transfer (A := A) hS h0 hf hm hpos hd)
  refine ⟨V,hV,?_⟩
  intro T hT h0' hsub'
  obtain ⟨h₂',hl'⟩ := hdual T hT hsub'
  exact Train.complete (Slot.dual (physical s) S A) T (Fintype.card P) hK hT h0' h₂' hl' (point_dim P) hrd

theorem observation_large (hK : 3 ≤ Fintype.card K) (hP : 3 ≤ Fintype.card P) :
    Generic (fun s : Scene K P => visible s → ObservationLaw s) :=
  (witnesses_large hK hP).mono fun _ h hs => observation hK hs h.1 (h.2 hs)

end OSG.RefRank
