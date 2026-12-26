import OSGFull.LocalChartAtRate
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

variable {A B : Type} [Fintype A] [Fintype B]

/-- The normalized model chart has the expected dimension. At any point
    passing the finite tests, its projected branch is cut out by the
    selected four-point equations with independent differentials. -/
theorem chart_branch (s : Model A B) (hf : fixed s) (hc : calibrated s)
    (hp : valid (samples s)) (ht : ∀ i, check i s ≠ 0) :
    let q := samples ∘ chartAtModel s
    let h := picture ∘ q
    Function.Injective (fderiv ℝ h 0) ∧
      ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h 0) (cropAll (logZ (q 0))) r (c r)) ∧
        ContDiffAt ℝ ∞ (equations c) (h 0) ∧ Defines h 0 (equations c) := by
  obtain ⟨l,hl⟩ := checked hp hc ht
  apply branch (chartAtModel s) 0 l (chart_smooth s).contDiffAt (chart_immersive hc) params_dim
  · rw [chart_center]
    exact Eventually.of_forall (chart_gauge hf hc)
  · rwa [chart_center]
  · rwa [chart_center]

theorem chart_normalized (s : Model A B) (hf : fixed s) (hc : calibrated s)
    (hz : P s (.inl 0) 2 = 1) (hp : valid (samples s)) :
    ∀ᶠ x in 𝓝 0, fixed (chartAtModel s x) ∧ calibrated (chartAtModel s x) ∧
      P (chartAtModel s x) (.inl 0) 2 = 1 ∧ valid (samples (chartAtModel s x)) := by
  have hv := visibility (q := samples ∘ chartAtModel s) (a := 0)
    (smooth_samples.comp (chart_smooth s)).continuous.continuousAt
    (by simpa only [Function.comp_apply,chart_center] using hp)
  filter_upwards [hv] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := chart_gauge hf hc x
  exact ⟨h₁,h₂,h₃.trans hz,hx⟩

end OSG.LocalFamily
