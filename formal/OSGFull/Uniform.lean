import OSGFull.Variation
import Mathlib.Topology.MetricSpace.Thickening
open Metric Set Filter
open scoped Topology
noncomputable section
namespace OSG.Uniform
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def defect (f : X → Y) (x v : X) (t : ℝ) := f (x+t • v)-f x-t • fderiv ℝ f x v

theorem compact_trial (K U : Set X) (f : X → Y) (hc : IsCompact K)
    (ho : IsOpen U) (hu : K ⊆ U) (hf : ∀ x ∈ U, ContDiffAt ℝ 2 f x) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ v : X, ∀ ε : ℝ, ‖v‖ ≤ ε → ε ≤ δ →
      ∀ t ∈ Icc (0:ℝ) 1, x+t • v ∈ U ∧ ‖defect f x v t‖ ≤ C*ε^2*t^2 := by
  obtain ⟨δ,hδ,hU⟩ := hc.exists_cthickening_subset_open ho hu
  let S := cthickening δ K
  have hs : IsCompact S := hc.cthickening
  have hj (x : X) (hx : x ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (hf x (hU hx)).fderiv_right (by norm_num)
  have hh : ContinuousOn (fderiv ℝ (fderiv ℝ f)) S := fun x hx =>
    ((hj x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) hh
  let C := max 0 b
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨δ,C,hδ,hC,fun x hx v ε hv hε t ht => ?_⟩
  let r := t*ε
  let T := closedBall x r
  have he := (norm_nonneg _).trans hv
  have hr : 0 ≤ r := mul_nonneg ht.1 he
  have hsub (z : X) (hz : z ∈ T) : z ∈ S :=
    mem_cthickening_of_dist_le z x δ K hx
      ((mem_closedBall.mp hz).trans ((mul_le_of_le_one_left he ht.2).trans hε))
  have hcv : Convex ℝ T := convex_closedBall _ _
  have ha : x ∈ T := mem_closedBall_self hr
  have H (z : X) (hz : z ∈ T) : ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ C*r := by
    have h := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (hj u (hsub u hu)).differentiableAt (by norm_num))
      (fun u hu => (hb u (hsub u hu)).trans (le_max_right 0 b)) ha hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hz
  have hl : ‖t • v‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hv ht.1
  have hy : x+t • v ∈ T := by simpa [T,mem_closedBall,dist_eq_norm] using hl
  have hg := hcv.norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => (hf u (hU (hsub u hu))).differentiableAt (by norm_num)) H ha hy
  rw [add_sub_cancel_left,map_smul] at hg
  refine ⟨hU (hsub _ hy),hg.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hl (mul_nonneg hC hr)).trans_eq (by unfold r;ring)

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem compare {ι : Type} {l : Filter ι} (d : ι → Y) (w : ι → X)
    (p : X → ℝ) (hw : ∀ x, |p x| ≤ ‖x‖) (a : ℝ) (ha : a ≠ 0)
    (e : ι → ℝ) (he : Tendsto e l (𝓝 0)) (C t : ℝ)
    (hm : ∀ᶠ i in l, ‖d i‖ ≤ C * (e i)^2 * t^2)
    (hp : Tendsto (fun i => p (w i)) l (𝓝 a)) : ∀ᶠ i in l, ‖d i‖ < ‖w i‖ := by
  have hz : Tendsto (fun i => C * (e i)^2 * t^2) l (𝓝 0) := by
    simpa using ((he.pow 2).const_mul C).mul_const (t^2)
  filter_upwards [hm, hz.eventually_lt hp.abs (abs_pos.mpr ha)] with i hi he'
  exact (hi.trans_lt he').trans_le (hw _)
end OSG.Uniform
