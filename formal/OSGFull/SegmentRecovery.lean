import OSGFull.SegmentInversion
import OSGFull.SegmentNormalization
open Matrix Module OSG.Four Filter ObsGeom OSG.LocalFamily
open scoped Topology ContDiff
noncomputable section
namespace OSG.Segment

variable {A B : Type} [Fintype A] [Fintype B]

def sceneState (s : Model A B) : State A B :=
  (picture (samples s),logZ (samples s))

theorem state_continuous {a : Model A B} (ha : valid (samples a)) :
    ContinuousAt sceneState a :=
  (((projection ha).1.continuousAt).prodMk ((projection ha).2.continuousAt)).comp
    smooth_samples.continuous.continuousAt

omit [Fintype A] [Fintype B] in
theorem record_calibrated {s : Model A B} (hc : calibrated s) (hp : valid (samples s))
    (hr : ∀ r, regular (stateTile r (sceneState s))) :
    record (sceneState s) =
      (picture (samples s),Real.log (samples s root 2),0) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext r
  exact (lift _ (hr r)).mpr (consistent hc hp r)

theorem local_sample_map {a : Model A B} (ha : valid (samples a))
    (hc : calibrated a) (hn : ∀ i, check i a ≠ 0) :
    ∃ f : Image A B → Space A B, ∀ᶠ s in 𝓝 a, calibrated s →
      f (picture (samples s)) = samples (align a s) ∧ unit (samples (align a s)) := by
  obtain ⟨l,hl⟩ := checked ha hc hn
  obtain ⟨g,hg⟩ := record_retraction (x := sceneState a) (consistent hc ha) hl
  let f (x : Image A B) := rebuild (g (x,Real.log (samples a root 2),0))
  refine ⟨f,?_⟩
  have h₀ : Tendsto (align a) (𝓝 a) (𝓝 a) := by
    simpa only [align_same ha] using (align_continuous ha).tendsto
  have h₁ : Tendsto (sceneState ∘ align a) (𝓝 a) (𝓝 (sceneState a)) :=
    (state_continuous ha).tendsto.comp h₀
  have h₂ : ∀ᶠ s in 𝓝 a, ∀ r, regular (stateTile r (sceneState (align a s))) := by
    refine eventually_all.mpr fun r => ?_
    have h := ((stateTile r).continuous.continuousAt (x := sceneState a)).tendsto.comp h₁
    exact h.eventually (regular_open (hl.reg r))
  have h₃ := visibility (q := samples) smooth_samples.continuous.continuousAt ha
  filter_upwards [h₁.eventually hg,h₂,h₃] with s hs hr hp hcal
  change g (record (sceneState (align a s))) = sceneState (align a s) at hs
  have hv := align_valid ha hp
  have hk : calibrated (align a s) := hcal
  rw [record_calibrated hk hv hr,align_picture ha hp,align_root a hp] at hs
  refine ⟨?_,anchor hv (hr seed)⟩
  unfold f
  rw [hs]
  exact recover hv

/-- Every relative rotation is a single-valued function of measured pixels
    on the same local calibrated branch. -/
theorem local_rotation_map {a : Model A B} (ha : valid (samples a))
    (hc : calibrated a) (hn : ∀ i, check i a ≠ 0) :
    ∃ f : Image A B → Camera A → M3, ∀ᶠ s in 𝓝 a, calibrated s →
      f (picture (samples s)) = relativeAt s := by
  obtain ⟨g,hg⟩ := local_sample_map ha hc hn
  refine ⟨fun x => restoreR (g x),?_⟩
  filter_upwards [hg] with s hs hcal
  obtain ⟨he,hu⟩ := hs hcal
  rw [he]
  exact funext fun i => read_relative (align a s) hcal hu i

theorem rotations_identified {a : Model A B} (ha : valid (samples a))
    (hc : calibrated a) (hn : ∀ i, check i a ≠ 0) :
    ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ t ∈ U, calibrated s → calibrated t →
      picture (samples s) = picture (samples t) → relativeAt s = relativeAt t := by
  obtain ⟨f,hf⟩ := local_rotation_map ha hc hn
  refine ⟨{s | calibrated s → f (picture (samples s)) = relativeAt s},hf,?_⟩
  intro s hs t ht h₁ h₂ he
  exact (hs h₁).symm.trans ((congrArg f he).trans (ht h₂))

end OSG.Segment
