import OSGFull.WheelGraph
import OSGFull.WheelRetraction
import OSGFull.SegmentIdentification
open Matrix OSG.LocalFamily ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Wheel

variable {n : ℕ}

def rotations (x : World n) : Field n := fun c => rotV (x.1 c)
def part (x : World n) (i : N n) (b : Bool) := block (rotations x) x.2.1 x.2.2 i b
def photos (x : World n) : Data n := fun i b => output (part x i b)

/-- Each half of a link is a copy of the three-camera seed. Its first
    sensor is a junction and both halves share the second sensor. -/
def initial (n : ℕ) : World n :=
  (0,fun c => ![0,T Segment.template (.inl 1),T Segment.template (.inl 2),
    T Segment.template (.inl 2)] c.2,fun _ _ => Segment.template.2.2)

theorem initial_rot (n : ℕ) : (initial n).1 = 0 := rfl

theorem initial_part (i : N n) (b : Bool) :
    part (initial n) i b = Segment.template := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext c
    exact rotV_zero
  · funext c
    rcases c with j|j
    · fin_cases j
      · change (0:V3) = T Segment.template (.inl 0)
        funext k
        fin_cases k <;> rfl
      · rfl
      · cases b <;> rfl
    · exact j.elim

theorem part_calibrated (x : World n) (i : N n) (b : Bool) :
    calibrated (part x i b) :=
  fun c => rotV_proper (x.1 (sensor i b c))

theorem part_smooth (i : N n) (b : Bool) :
    ContDiff ℝ 1 (fun x : World n => part x i b) := by
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun c => ?_
    exact rotV_contDiff.comp (f := fun x : World n => x.1 (sensor i b c)) (by fun_prop)
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun c => ?_
    change ContDiff ℝ 1 (fun x : World n => x.2.1 (sensor i b c))
    fun_prop
  · change ContDiff ℝ 1 (fun x : World n => x.2.2 i b)
    fun_prop

theorem part_cont (i : N n) (b : Bool) : Continuous (fun x : World n => part x i b) :=
  (part_smooth i b).continuous

theorem photos_smooth (n : ℕ) : ContDiffAt ℝ 1 (photos (n := n)) (initial n) := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b => ?_
  have h : valid (samples (part (initial n) i b)) := by
    rw [initial_part]
    exact Segment.template_valid
  exact (projection h).1.comp (f := fun x : World n => samples (part x i b)) (initial n)
    ((smooth_samples.comp (part_smooth i b)).contDiffAt)

end OSG.Wheel
