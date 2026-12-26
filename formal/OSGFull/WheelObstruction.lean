import OSGFull.WheelExclude
import OSGFull.WheelRegular
open Matrix OSG.LocalFamily OSG.Segment Filter Set Module
open scoped Topology
noncomputable section
namespace OSG.Wheel
variable {n : ℕ}

def visible (x : World n) := ∀ i b, valid (samples (part x i b))
def rankAt (x : World n) := finrank ℝ (LinearMap.range (fderiv ℝ photos x).toLinearMap)

theorem around (n : ℕ) (U : Set Model3) (hu : U ∈ 𝓝 template) :
    ∀ᶠ x in 𝓝 (initial n), near (interior U) x ∧ visible x ∧ ready x := by
  have hnear : ∀ᶠ x in 𝓝 (initial n), near (interior U) x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    apply (part_cont i b).continuousAt.eventually
    simp only [initial_part]
    exact interior_mem_nhds.mpr hu
  have hvis : ∀ᶠ x in 𝓝 (initial n), visible x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    exact visibility (q := samples ∘ fun y => part y i b)
      (smooth_samples.continuous.comp (part_cont i b)).continuousAt
      (by simpa only [Function.comp_apply,initial_part] using template_valid)
  exact hnear.and (hvis.and (ready_near n))

def impossible (k : ℕ) (x : World n) (V : Set (World n)) :=
  ∀ (L : Type) (p : L → Data n → Prop), (∀ j, reads (p j) k) →
    ¬(∀ᶠ y in 𝓝 (photos x), y ∈ photos '' V ↔ ∀ j, p j y)

theorem sparse (k n : ℕ) (hn : 0 < n) (hk : 2*k ≤ n) :
    ∃ x : World n, ∃ U ∈ 𝓝 x, IsOpen U ∧
      (∀ z ∈ U, visible z ∧ ContDiffAt ℝ 1 photos z ∧ rankAt z = rankAt x) ∧
      ∀ V ∈ 𝓝 x, V ⊆ U → impossible k x V := by
  obtain ⟨S,hs,idS⟩ := identifiable
  obtain ⟨x,⟨hx,Hvisible,hr⟩,hrank⟩ := regular_near photos (initial n) (photos_smooth n)
    {z | near (interior S) z ∧ visible z ∧ ready z} (around n S hs)
  have hn' : ∀ᶠ z in 𝓝 x, near S z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    exact (part_cont i b).continuousAt.eventually (mem_interior_iff_mem_nhds.mp (hx i b))
  have hv : ∀ᶠ z in 𝓝 x, visible z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    exact visibility (q := samples ∘ fun y => part y i b)
      (smooth_samples.continuous.comp (part_cont i b)).continuousAt (Hvisible i b)
  obtain ⟨U,hu,ho,hxU⟩ := mem_nhds_iff.mp (hrank.and (hn'.and hv))
  refine ⟨x,U,ho.mem_nhds hxU,ho,fun z hz =>
    ⟨(hu hz).2.2,(hu hz).1⟩,fun V hV hsub L p hp => ?_⟩
  have hc := hrank.self_of_nhds.1.continuousAt
  exact conflict photos x V (disturbed x) (limit x hr hc hn)
    (excluded x S idS hx V (fun _ hz => (hu (hsub hz)).2.1))
    (fill x hr hc V hV) k hk L p hp

theorem unbounded (k : ℕ) :
    ∃ x : World (2*k+1), ∃ U ∈ 𝓝 x, IsOpen U ∧
      (∀ z ∈ U, visible z ∧ ContDiffAt ℝ 1 photos z ∧ rankAt z = rankAt x) ∧
      ∀ V ∈ 𝓝 x, V ⊆ U → impossible k x V :=
  sparse k (2*k+1) (by omega) (by omega)
end OSG.Wheel
