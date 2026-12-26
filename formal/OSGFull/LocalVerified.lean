import OSGFull.LocalBorderCert
import OSGFull.LocalAnchors
import OSGFull.LocalCertSeed
import OSGFull.LocalCertView
import OSGFull.LocalCertTrack
import OSGFull.LocalCertEdge
open Matrix Module OSG.Four OSG.Border Filter ObsGeom Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

/-- All four bordered minors and eight anchor tests for the concrete 4 × 5 scene. -/
theorem all_checks (i : Cell Unit Unit ⊕ Row Unit Unit) : check i witness ≠ 0 := by
  rcases i with g | r
  · simp only [check,Sum.elim_inl]
    rcases g with a|a|a|⟨a,b⟩ <;> cases a
    · exact determinant_of_certificate (by decide) verifiedSeed
    · exact determinant_of_certificate (by decide) verifiedView
    · exact determinant_of_certificate (by decide) verifiedTrack
    · cases b
      exact determinant_of_certificate (by decide) verifiedEdge
  · simp only [check,Sum.elim_inr]
    exact anchors r

variable {A B X : Type} [Fintype A] [Fintype B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem verified_local_family (s : X → Model A B) (U : Set X)
    (hu : IsOpen U) (hU : IsPreconnected U)
    (hs : AnalyticOnNhd ℝ s U) (hi : ∀ a ∈ U, Function.Injective (fderiv ℝ s a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ x ∈ U, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = 1)
    (hp : ∀ x ∈ U, valid (samples (s x)))
    (hw' : clone witness ∈ s '' U)
    (V : Set X) (ho : IsOpen V) (hV : V ⊆ U) (hv : V.Nonempty) :
    let q := samples ∘ s
    let h := picture ∘ q
    ∃ x ∈ V, ∀ᶠ a in 𝓝 x, Function.Injective (fderiv ℝ h a) ∧
      ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h a) (cropAll (logZ (q a))) r (c r)) ∧
        ContDiffAt ℝ ∞ (equations c) (h a) ∧ Defines h a (equations c) := by
  exact from_template s U hu hU hs hi dim hf hp all_checks hw' V ho hV hv

end OSG.LocalFamily
