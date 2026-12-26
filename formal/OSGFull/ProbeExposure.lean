import OSGFull.ProbeGauge
import OSGFull.ProbeOverwrite
import OSGFull.ExposureTest
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type} [Fintype C] [Fintype P] {s : Boundary C P}

theorem target_exists (hs : Calibrated s) :
    ∃ z : Private C P, coords z.2 = s ∧ Admissible z.1 z.2 ∧ Test (inFrame z.1 z.2) := by
  let K : C → Camera := fun i => (Matrix.of (s.1 i).1,(s.1 i).2)
  obtain ⟨a,w,he,ha,ht⟩ := construct K s.2 hs
  refine ⟨(a,w),?_,ha,ht⟩
  change coords w = s
  rw [← coords_boundary,he]
  rfl

def targetScene (hs : Calibrated s) : Private C P := (target_exists hs).choose

theorem target_spec (hs : Calibrated s) :
    let z := targetScene hs
    coords z.2 = s ∧ Admissible z.1 z.2 ∧ Test (inFrame z.1 z.2) :=
  (target_exists hs).choose_spec

def baselineData (hs : Calibrated s) := direct (targetScene hs).1 (targetScene hs).2

def shift (y : Measurements C P) (x : Index C P → ℝ) := unpixels (x + pixels y)

omit [Fintype C] [Fintype P] in
theorem shift_zero (y : Measurements C P) : shift y 0 = y := by
  rw [shift,zero_add,unpixels_pixels]

omit [Fintype C] [Fintype P] in
theorem shift_residual (y : Measurements C P) (u : Boundary C P) (z : Private C P) :
    shift y (residual y u z) = recorded u z := by
  rw [shift,residual,sub_add_cancel,unpixels_pixels]

theorem shift_smooth (y : Measurements C P) : ContDiff ℝ 2 (shift y) :=
  (unpixels_analytic.of_le (by simp)).comp (f := fun x => x + pixels y) (by fun_prop)

theorem readout_exists (hs : Calibrated s) :
    ∃ f : (Index C P → ℝ) → Boundary C P, f 0 = s ∧ ContDiffAt ℝ 2 f 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ u z, permitted u z → residual (baselineData hs) u z = x →
        Gauge u (f x) := by
  obtain ⟨he,ha,ht⟩ := target_spec hs
  obtain ⟨f,hf,hb,hl⟩ := physical_inverse ha ht
  let y := baselineData hs
  have hv : shift y 0 = direct (targetScene hs).1 (targetScene hs).2 := shift_zero y
  refine ⟨f ∘ shift y,?_,?_,?_⟩
  · rw [Function.comp_apply,hv,hb,he]
  · apply ContDiffAt.comp 0 _ (shift_smooth y).contDiffAt
    rw [hv]
    exact hf
  have hc := ((shift_smooth y).continuous.continuousAt (x := 0)).tendsto
  rw [hv] at hc
  filter_upwards [hc.eventually hl] with x hx u z hu eq
  have hy : direct z.1 (placed u z) = shift y x := by
    rw [← eq]
    exact (shift_residual y u z).symm
  obtain ⟨hn,hm⟩ := hx z.1 (placed u z) hu.2 hy
  rw [Function.comp_apply,hm]
  exact match_gauge ha ht hu.2 hn hu.1 rfl

/-- Full physical finite test. The centered observation vector itself
    supplies the coordinates used for the supporting quadratic. -/
def exposure (hs : Calibrated s) :
    Exposure.Test (Index C P) (Index C P → ℝ) (Boundary C P) (Private C P) Gauge s where
  fit := permitted
  obs := residual (baselineData hs)
  ref := targetScene hs
  valid := by
    obtain ⟨he,ha,_⟩ := target_spec hs
    exact ⟨hs.chart,by rw [actual hs he]; exact ha⟩
  zero := by
    rw [residual,recorded,actual hs (target_spec hs).1,baselineData,sub_self]
  opened := permitted_open
  continuous := fun _ _ h => residual_cont h _
  readout := (readout_exists hs).choose
  base := (readout_exists hs).choose_spec.1
  smooth := (readout_exists hs).choose_spec.2.1
  H := id
  centered := rfl
  regular := contDiffAt_id
  immersive := by
    rw [fderiv_id]
    exact fun _ _ h => h
  gauge := by
    intro u z hv hc
    refine ⟨_,hc,?_⟩
    filter_upwards [hc.eventually (readout_exists hs).choose_spec.2.2] with i hi
    exact ⟨rfl,hi _ _ (hv i) rfl⟩

end OSG.Probe
