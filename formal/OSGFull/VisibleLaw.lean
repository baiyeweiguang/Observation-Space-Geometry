import OSGFull.VisibleDense
import OSGFull.LocalVerified
noncomputable section
open OSG.Four OSG.LocalFamily OSG.Border Matrix Set Filter ObsGeom Module
open scoped ContDiff Topology
namespace OSG.Visible
variable {A B : Type} [Fintype A] [Fintype B]

def conclusion (s : Model A B) :=
  let q := samples ∘ chartAtModel s
  let h := picture ∘ q
  Function.Injective (fderiv ℝ h 0) ∧
    ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h 0) (cropAll (logZ (q 0))) r (c r)) ∧
      ContDiffAt ℝ ∞ (equations c) (h 0) ∧ Defines h 0 (equations c)

theorem codimension :
    Fintype.card (Row A B) =
      (2 * Fintype.card (Camera A) * Fintype.card (Point B) + 7) -
        (6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B)) := by
  have h := dimension (A := A) (B := B)
  have he : finrank ℝ (Image A B) = 2 * Fintype.card (Camera A) * Fintype.card (Point B) := by
    simp [Image,Spot]
    ring
  rw [he] at h
  omega

theorem generic_local (s : Model A B) (hs : Good s) (V : Set (Model A B)) (hv : V ∈ 𝓝 s) :
    ∃ a ∈ V, Good a ∧ tests a ∧ conclusion a ∧
      ∀ᶠ b in 𝓝 a, Good b → tests b ∧ conclusion b := by
  obtain ⟨a,ha,hg,ht⟩ := dense_of_witness all_checks hs hv
  refine ⟨a,ha,hg,ht,chart_branch a hg.1 hg.2.1 hg.2.2.1 ht,?_⟩
  filter_upwards [near_tests hg ht] with b hb h
  exact ⟨hb,chart_branch b h.1 h.2.1 h.2.2.1 hb⟩

theorem local_law :
    Fintype.card (Row A B) + 6*Fintype.card (Camera A) + 3*Fintype.card (Point B) =
      2*Fintype.card (Camera A)*Fintype.card (Point B) + 7 ∧
    (∀ s : Model A B, Good s → tests s → conclusion s) ∧
    (∀ s : Model A B, Good s → ∀ V ∈ 𝓝 s,
      ∃ a ∈ V, Good a ∧ ∀ᶠ b in 𝓝 a, Good b → tests b ∧ conclusion b) := by
  refine ⟨?_,fun s hs ht => chart_branch s hs.1 hs.2.1 hs.2.2.1 ht,?_⟩
  · rw [dimension]
    simp [Image,Spot]
    ring
  intro s hs V hv
  obtain ⟨a,ha,hg,_,_,hn⟩ := generic_local s hs V hv
  exact ⟨a,ha,hg,hn⟩

end OSG.Visible
