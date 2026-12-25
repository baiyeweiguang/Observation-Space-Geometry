import Seam.Anchor
/-! A fixed world origin is used in all camera blocks. -/
noncomputable section
namespace Seam
abbrev V3 := ℝ × ℝ × ℝ
def dot3 (a b : V3) : ℝ := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross3 (a b : V3) : V3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def scale3 (a : ℝ) (b : V3) : V3 := (a*b.1,a*b.2.1,a*b.2.2)

theorem pixel_tangent (a b x y z : ℝ) (hz : z ≠ 0) :
    dot3 (a/z,b/z,-(a*x+b*y)/z^2) (x,y,z) = 0 := by
  unfold dot3
  dsimp
  field_simp
  ring

theorem twist_pairing (X f v w : V3) :
    dot3 f (v+cross3 w X) = dot3 f v+dot3 (cross3 X f) w := by
  simp [dot3,cross3]
  ring

theorem line_incidence (X Y f g : V3) :
    dot3 (X-Y) (cross3 X f-cross3 Y g) = dot3 (cross3 X Y) (f-g) := by
  simp [dot3,cross3]
  ring

theorem common_turn (X Y f g : V3) :
    dot3 (f-g) (-(cross3 X Y)) + dot3 (cross3 X f-cross3 Y g) (X-Y) = 0 := by
  simp [dot3,cross3]
  ring

theorem moment_shift (X Y f g : V3) :
    (cross3 X f-cross3 Y g)-cross3 Y (f-g) = cross3 (X-Y) f := by
  ext <;> simp [cross3] <;> ring

theorem triple_cross (d f : V3) :
    cross3 (cross3 d f) d = scale3 (dot3 d d) f-scale3 (dot3 d f) d := by
  ext <;> simp [cross3,dot3,scale3] <;> ring

theorem axial_component (X Y o f g : V3)
    (hf : dot3 (X-o) f=0) (hg : dot3 (Y-o) g=0) :
    dot3 (X-Y) f = -dot3 (Y-o) (f-g) := by
  simp only [dot3,Prod.fst_sub,Prod.snd_sub] at *
  linarith

theorem recover_force (X Y o f g : V3)
    (hf : dot3 (X-o) f=0) (hg : dot3 (Y-o) g=0) :
    let F := f-g
    let M := cross3 X f-cross3 Y g
    cross3 (M-cross3 Y F) (X-Y) - scale3 (dot3 (Y-o) F) (X-Y) =
      scale3 (dot3 (X-Y) (X-Y)) f := by
  dsimp only
  rw [moment_shift,triple_cross,axial_component X Y o f g hf hg]
  ext <;> simp [scale3]

theorem line_perpendicular (X Y : V3) :
    dot3 (X-Y) (cross3 X Y)=0 := by
  simp [dot3,cross3]
  ring

end Seam
