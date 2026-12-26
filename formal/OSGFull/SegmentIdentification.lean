import OSGFull.SegmentRecovery
import OSGFull.LocalVerified
open Matrix Filter ObsGeom OSG.LocalFamily
open scoped Topology
noncomputable section
namespace OSG.Segment

def template : Model Empty Empty := clone witness

def relative (s : Model Empty Empty) := R s (.inl 1) * (R s (.inl 0))ᵀ

theorem template_calibrated : calibrated template :=
  fun i => visible_witness.2.1 (foldId i)

theorem template_valid : valid (samples template) :=
  fun e => visible_witness.2.2.1 (foldId e.1,foldId e.2)

theorem template_checked (i : Cell Empty Empty ⊕ Row Empty Empty) :
    check i template ≠ 0 := transfer witness all_checks i

theorem template_relative : relative template = 1 := by
  change (1:M3) * (1:M3)ᵀ = 1
  rw [transpose_one,Matrix.mul_one]

/-- Two actual calibrated scenes, both sufficiently close to the three-camera
    seed, agree on the junction rotation whenever all their observed pixels agree. -/
theorem identifiable :
    ∃ U ∈ 𝓝 template, ∀ s ∈ U, ∀ t ∈ U, calibrated s → calibrated t →
      picture (samples s) = picture (samples t) → relative s = relative t := by
  obtain ⟨U,hU,h⟩ := rotations_identified template_valid template_calibrated template_checked
  exact ⟨U,hU,fun s hs t ht h₁ h₂ he => congrFun (h s hs t ht h₁ h₂ he) (.inl 1)⟩

end OSG.Segment
