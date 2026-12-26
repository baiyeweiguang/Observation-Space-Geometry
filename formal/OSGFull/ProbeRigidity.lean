import OSGFull.ProbeWorldInverse
import OSGFull.ProbeCost
import OSGFull.ProbeObserve
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {C P : Type} [Fintype C] [Fintype P] {s : World C P}

/-- All camera and point coordinates, after matching the distance
    between the two references, converge to their target values. -/
theorem convergence (hs : Test s) (a : ℕ → World C P) (ha : ∀ n, Physical (a n))
    (hc : Tendsto (fun n => total (observe (a n)) (observe s)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (a n).1.2.1 ≠ 0) ∧
      Tendsto (fun n => fixGauge s (a n)) atTop (𝓝 s) := by
  obtain ⟨f,hf,he,hl⟩ := world_inverse hs
  have hy := total_limit (x := fun n => observe (a n)) hc
  have hv := hy.eventually hl
  have ht := hf.continuousAt.tendsto.comp hy
  rw [he] at ht
  exact ⟨hv.mono (fun n hn => (hn _ (ha n) rfl).1),
    ht.congr' (hv.mono fun n hn => (hn _ (ha n) rfl).2)⟩

/-- Kernel of the physical test differential on calibrated velocities
    with the reference frame and reference distance fixed. -/
theorem zero_velocity (hs : Test s) (a : ℝ → World C P) (ha : a 0 = s)
    (hv : ∀ᶠ t in 𝓝 0, Physical (a t) ∧ len (a t).1.2.1 = len s.1.2.1)
    (v : World C P) (h : HasDerivAt a v 0) (hz : fderiv ℝ observe s v = 0) : v = 0 := by
  obtain ⟨f,hf,_,he⟩ := world_inverse hs
  have hi := ((observe_smooth hs.physical).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h ha.symm
  rw [hz] at hi
  have hq := (hf.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (by simp [ha])
  rw [map_zero] at hq
  refine h.unique (hq.congr_of_eventuallyEq ?_)
  have ht : Tendsto (observe ∘ a) (𝓝 0) (𝓝 (observe s)) := by
    simpa only [Function.comp_apply,ha] using hi.continuousAt.tendsto
  filter_upwards [hv,ht.eventually he] with t ht hu
  exact ((hu _ ht.1 rfl).2.trans (fixed_target hs ht.2)).symm

/-- Equivalent coordinate statement in any immersed chart of the fixed
    gauge. Here the chart may cover the boundary and all auxiliary variables. -/
theorem image_injective {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : Test s) (a : X → World C P) (x : X) (ha : a x = s)
    (hv : ∀ᶠ t in 𝓝 x, Physical (a t) ∧ len (a t).1.2.1 = len s.1.2.1)
    (h : DifferentiableAt ℝ a x) (hi : Function.Injective (fderiv ℝ a x)) :
    Function.Injective (fderiv ℝ (observe ∘ a) x) := by
  obtain ⟨f,hf,_,he⟩ := world_inverse hs
  have hd := (show DifferentiableAt ℝ observe (a x) by rw [ha]; exact (observe_smooth hs.physical).differentiableAt le_rfl).comp x h
  have H : DifferentiableAt ℝ f ((observe ∘ a) x) := by
    rw [Function.comp_apply,ha]
    exact hf.differentiableAt le_rfl
  have hq := H.hasFDerivAt.comp x hd.hasFDerivAt
  have ht : Tendsto (observe ∘ a) (𝓝 x) (𝓝 (observe s)) := by
    simpa only [Function.comp_apply,ha] using hd.continuousAt.tendsto
  have hE : a =ᶠ[𝓝 x] f ∘ observe ∘ a := by
    filter_upwards [hv,ht.eventually he] with t ht hu
    exact ((hu _ ht.1 rfl).2.trans (fixed_target hs ht.2)).symm
  rw [(hq.congr_of_eventuallyEq hE).fderiv] at hi
  exact fun _ _ h' => hi (congrArg (fderiv ℝ f ((observe ∘ a) x)) h')

end OSG.Probe
