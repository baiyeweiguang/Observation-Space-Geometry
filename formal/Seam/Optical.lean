import Seam.Anchor
/-! Explicit pinhole constructions. Losses here are half sums over camera pairs. -/
noncomputable section
namespace Seam

theorem reduce_pair (X Y r b z : ℝ) :
    ((X+r)/z-b)^2+((X-r)/z+b)^2+2*(Y/z)^2 =
    2*((r/z-b)^2+(X/z)^2+(Y/z)^2) := by
  rw [add_div,sub_div]
  ring

def tripleCost (z t s : ℝ) :=
  ((3+t)/(z-2)+10)^2+((-24+s)/(z-3)-26)^2+(30/(z-4)-43/2)^2

set_option maxHeartbeats 900000 in
theorem triple_square {z : ℝ} (hz : z<2) :
    tripleCost z 0 0 = 4949/4+((z+1)*z*(z-1)/((z-2)*(z-3)*(z-4)))^2 := by
  have h₂ : z-2≠0 := by linarith
  have h₃ : z-3≠0 := by linarith
  have h₄ : z-4≠0 := by linarith
  unfold tripleCost
  field_simp
  ring

theorem three_wells {z : ℝ} (hz : z<2) :
    4949/4 ≤ tripleCost z 0 0 ∧
    (tripleCost z 0 0=4949/4 ↔ z= -1 ∨ z=0 ∨ z=1) := by
  rw [triple_square hz]
  have h₂ : z-2≠0 := by linarith
  have h₃ : z-3≠0 := by linarith
  have h₄ : z-4≠0 := by linarith
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_⟩
  rw [add_eq_left]
  simp [div_eq_zero_iff,h₂,h₃,h₄,sub_eq_zero,or_assoc,add_eq_zero_iff_eq_neg]

theorem frozen_differences (t s : ℝ) :
    tripleCost (-1) t s - tripleCost 0 t s =
      5/2*t-2*s+(1/9-1/4)*t^2+(1/16-1/9)*s^2 ∧
    tripleCost 1 t s - tripleCost 0 t s =
      -11/2*t+2*s+(1-1/4)*t^2+(1/4-1/9)*s^2 := by
  unfold tripleCost
  constructor <;> ring

theorem transverse_triple :
    (5/2:ℝ)*2-(-2)*(-11/2)= -6 := by norm_num

def flatCost (z t : ℝ) := ((-1)/(z-1)-3)^2+((4+t)/(z-2))^2

theorem flat_square {z : ℝ} (hz : z<1) (t : ℝ) :
    flatCost z t=8+(z^2/((z-1)*(z-2)))^2+(8*t+t^2)/(z-2)^2 := by
  have h₁ : z-1≠0 := by linarith
  have h₂ : z-2≠0 := by linarith
  unfold flatCost
  field_simp
  ring

theorem flat_quotient {z : ℝ} (hz : z<1) (t : ℝ) :
    flatCost z t - (8+2*t) =
       z^4/((1-z)^2*(2-z)^2) + 2*t*z*(4-z)/(2-z)^2 + t^2/(2-z)^2 := by
  rw [flat_square hz]
  rw [show 1-z= -(z-1) by ring,show 2-z= -(z-2) by ring]
  have h₁ : z-1≠0 := by linarith
  have h₂ : z-2≠0 := by linarith
  field_simp
  ring

theorem quartic_tilt (z a : ℝ) :
    z^4/4- a^3*z+3*a^4/4 = (z-a)^2*((z+a)^2+2*a^2)/4 := by ring

theorem tilt_min (z a : ℝ) :
    -(3*a^4/4) ≤ z^4/4-a^3*z := by
  have h : 0 ≤ (z-a)^2*((z+a)^2+2*a^2)/4 := by positivity
  linarith [quartic_tilt z a]

end Seam
