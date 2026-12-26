import OSGFull.LocalScene
open Matrix Module OSG.Four Filter ObsGeom
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {A B X : Type} [Fintype A] [Fintype B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [Fintype A] [Fintype B] in
theorem anchor {q : Space A B} (hp : valid q)
    (hr : regular (read seed (picture q),crop seed (logZ q))) : unit q := by
  unfold unit basis
  rw [ObsGeom.frame_det]
  unfold regular off at hr
  simp only [lift_sample hp] at hr
  exact hr

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem visibility {q : X → Space A B} {a : X} (hq : ContinuousAt q a) (hp : valid (q a)) :
    ∀ᶠ x in 𝓝 a, valid (q x) := by
  apply eventually_all.mpr
  intro e
  exact (continuousAt_pi.mp (continuousAt_pi.mp hq e) 2).eventually (lt_mem_nhds (hp e))

/-- The chart s describes extrinsics and landmarks before projection. Only the
    coordinates of the physical scene are required to give an immersion. -/
theorem branch (s : X → Model A B) (a : X) (l : Covectors A B)
    (hs : ContDiffAt ℝ 1 s a) (hi : Function.Injective (fderiv ℝ s a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ᶠ x in 𝓝 a, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = P (s a) (.inl 0) 2)
    (hp : valid (samples (s a)))
    (ht : Tests (picture (samples (s a))) (cropAll (logZ (samples (s a)))) l) :
    let q := samples ∘ s
    let h := picture ∘ q
    Function.Injective (fderiv ℝ h a) ∧
    ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h a) (cropAll (logZ (q a))) r (c r)) ∧
      ContDiffAt ℝ ∞ (equations c) (h a) ∧ Defines h a (equations c) := by
  let q := samples ∘ s
  have hq : ContDiffAt ℝ 1 q a := smooth_samples.contDiffAt.comp a hs
  have hv := visibility hq.continuousAt hp
  have hu : unit (q a) := anchor hp (ht.reg seed)
  have hc : ∀ᶠ x in 𝓝 a, ∀ r, compatible (read r (picture (q x)),crop r (logZ (q x))) := by
    filter_upwards [hf,hv] with x hx hv'
    exact consistent hx.2.1 hv'
  have hk : ∀ᶠ x in 𝓝 a, q x root 2 = q a root 2 := by
    filter_upwards [hf] with x hx
    change samples (s x) (.inl 0,.inl 0) 2 = samples (s a) (.inl 0,.inl 0) 2
    rw [world_points hx.1,world_points hf.self_of_nhds.1,hx.2.2]
  have he : s =ᶠ[𝓝 a] restore ∘ q := by
    have hh : ContinuousAt (fun x => (basis (q x) (.inl 0)).det) a :=
      smooth_det.continuous.continuousAt.comp hq.continuousAt
    filter_upwards [hf,hh.eventually_ne hu] with x hx hx'
    exact (restore_scene hx.1 hx.2.1 hx').symm
  have hq' : Function.Injective (fderiv ℝ q a) := by
    have hd := ((smooth_restore hu).differentiableAt le_rfl).hasFDerivAt.comp a
      (hq.differentiableAt le_rfl).hasFDerivAt
    rw [(hd.congr_of_eventuallyEq he).fderiv] at hi
    exact fun _ _ h => hi (congrArg (fderiv ℝ restore (q a)) h)
  have hh := immersion q a l hq hq' hv hk hc ht
  refine ⟨hh,family (picture ∘ q) a (fun x => cropAll (logZ (q x))) l
    ((projection hp).1.comp a hq) hh dim ?_ hc ht⟩
  have hlog : ContinuousAt (logZ ∘ q) a := (ContDiffAt.comp a ((projection hp).2) hq).continuousAt
  exact continuousAt_pi.mpr fun r => (crop r).continuous.continuousAt.comp (f := logZ ∘ q) hlog
end OSG.LocalFamily
