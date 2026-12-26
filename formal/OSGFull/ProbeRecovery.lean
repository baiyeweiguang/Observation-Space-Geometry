import OSGFull.ProbePhysical
open Matrix Module ObsGeom Filter Finset
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

/-- Total squared error of the 16 ordinary two-coordinate measurements. -/
def cost (y z : Image) := ∑ j, ∑ b, ∑ k, (y j b k - z j b k)^2

theorem dominates (y z : Image) (j : Fin 8) (b : Bool) (k : Fin 2) :
    (y j b k - z j b k)^2 ≤ cost y z := by
  let f := fun j b k => (y j b k - z j b k)^2
  apply le_trans (single_le_sum (f := f j b) (fun _ _ => sq_nonneg _) (mem_univ k))
  apply le_trans (single_le_sum (f := fun b => ∑ k, f j b k)
    (fun b _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ b))
  exact single_le_sum (f := fun j => ∑ b, ∑ k, f j b k)
    (fun j _ => sum_nonneg fun b _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ j)

theorem cost_limit {y : ℕ → Image} {z : Image}
    (h : Tendsto (fun n => cost (y n) z) atTop (𝓝 0)) : Tendsto y atTop (𝓝 z) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun k => ?_
  have hs := (squeeze_zero (fun n => sq_nonneg (y n j b k - z j b k))
    (fun n => dominates (y n) z j b k) h).sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hs

variable {s : Scene} {p : Slot} {i j : Fin 8}

theorem nearby_rays (hr : Regular (rays (image s)) p i j) :
    ∀ᶠ y in 𝓝 (image s), Regular (rays y) p i j :=
  rays_smooth.continuous.continuousAt.tendsto.eventually (regular_open hr)

/-- The candidate scenes are arbitrary legal scenes. They need not start
    in a neighborhood of s, nor have bounded depths or separated centers. -/
theorem pair_rigidity (hs : legal s) (hr : Regular (rays (image s)) p i j)
    (a : ℕ → Scene) (ha : ∀ n, legal (a n))
    (hc : Tendsto (fun n => cost (image (a n)) (image s)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (a n).2.1 ≠ 0) ∧
    Tendsto (fun n => normalized (a n)) atTop (𝓝 (normalized s)) := by
  have hy := cost_limit (y := fun n => image (a n)) hc
  have h := hy.eventually (nearby_rays hr)
  refine ⟨h.mono (fun n hn => baseline_ne (scene_fit (ha n)) hn.det),?_⟩
  have ht := (reconstruct_smooth hs hr).continuousAt.tendsto.comp hy
  rw [reconstruct_eq hs hr] at ht
  exact ht.congr' (h.mono fun n hn => reconstruct_eq (ha n) hn)

theorem fixed_eq {a : Scene} (h : len a.2.1 = 1) : normalized a = a := by
  simp [normalized,dir,h]

/-- Injectivity on all physical tangent velocities in the unit-baseline gauge. -/
theorem differential_injective (hs : legal s) (hr : Regular (rays (image s)) p i j)
    (a : ℝ → Scene) (ha : a 0 = s) (hv : ∀ᶠ t in 𝓝 0, legal (a t) ∧ len (a t).2.1 = 1)
    (v : Scene) (h : HasDerivAt a v 0) (hz : fderiv ℝ image s v = 0) : v = 0 := by
  have hi := ((image_smooth hs).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h ha.symm
  rw [hz] at hi
  have hq := ((reconstruct_smooth hs hr).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hi (by simp [ha])
  rw [map_zero] at hq
  apply h.unique
  apply hq.congr_of_eventuallyEq
  have ht : Tendsto (image ∘ a) (𝓝 0) (𝓝 (image s)) := by
    simpa only [Function.comp_apply,ha] using hi.continuousAt.tendsto
  filter_upwards [hv,ht.eventually (nearby_rays hr)] with t ht hu
  exact ((reconstruct_eq ht.1 hu).trans (fixed_eq ht.2)).symm

end OSG.Probe
