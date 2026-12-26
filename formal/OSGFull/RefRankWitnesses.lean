import OSGFull.RefRankTransfer
import OSGFull.RefRankPhysical
import OSGFull.TrainComplete
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable [DecidableEq K] [DecidableEq P]

def SmallMotion (s : Scene K P) : Prop :=
  ∀ i : K, Function.Surjective
      (side (fun j : ↥({i}ᶜ : Finset K) => j.val) (orientation s) (sight s)).mulVec ∧
    ∃ z, Profile s z (profile s) ∧
      ∃ᶠ x in 𝓝 0, (mixedLeft s x (z x) i).rank = 3 * Fintype.card P

theorem witnesses (hs : visible s) (he : Exact (orientation s) (sight s))
    (hm : Fintype.card P ≤ 2 → SmallMotion s) :
    Train.Witnesses (physical s) (Fintype.card P) := by
  intro A
  let t := min A.1.card A.1ᶜ.card
  let n := Fintype.card P
  have ht : 0 < t := lt_min (Finset.card_pos.mpr A.2.1) (Finset.card_pos.mpr A.2.2)
  change ∃ᶠ x in 𝓝 0, (cutMatrix A (profile s) x).rank = min (6*t) (3*n)
  by_cases h : t = 1 ∧ n ≤ 2
  · have hn : A.1.card = 1 ∨ A.1ᶜ.card = 1 := by unfold t at h ht; omega
    have hi : ∃ i, A.1 = {i} ∨ A.1ᶜ = {i} := by
      rcases hn with h₁|h₂
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
        exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₂
        exact ⟨i,Or.inr hi⟩
    obtain ⟨i,hi⟩ := hi
    obtain ⟨hS,z,hz,hz'⟩ := hm h.2 i
    rw [min_eq_right (show 3*n ≤ 6*t by omega)]
    exact hz.transfer hs he A i hi hS hz'
  have hcap : cap t n = min (6*t) (3*n) := by
    by_cases ht' : 2 ≤ t
    · exact multi_value t n ht'
    have h1 : t = 1 := by omega
    rw [h1,single_value]
    omega
  intro hnot
  exact hnot.self_of_nhds ((profile_rank hs he A).trans hcap)

theorem witnesses_large (hK : 3 ≤ Fintype.card K) (hP : 3 ≤ Fintype.card P) :
    Generic (fun s : Scene K P => Exact (orientation s) (sight s) ∧
      (visible s → Train.Witnesses (physical s) (Fintype.card P))) := by
  apply (reference hK).mono
  intro s he
  exact ⟨he,fun hs => witnesses hs he (fun hn => by omega)⟩

end OSG.RefRank
