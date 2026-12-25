import DualBA.Core

namespace DualBA
noncomputable section

def pair (a s t : ℝ) : ℝ := (s-a*t)^2 / (2*(1+t^2))
def depth (a s t : ℝ) : ℝ := (a+s*t)/(1+t^2)

theorem den_pos (t : ℝ) : 0 < 1+t^2 := by positivity

theorem disparity (u m h d : ℝ) :
    (u+h/2-(m+d/2))^2+(u-h/2-(m-d/2))^2 =
      2*(u-m)^2+(h-d)^2/2 := by ring

theorem completed (a s t h : ℝ) :
    ((h-a)^2+(t*h-s)^2)/2 =
      pair a s t + (1+t^2)*(h-depth a s t)^2/2 := by
  have hd := den_pos t
  unfold pair depth
  field_simp
  ring

theorem pair_bound (a s t h : ℝ) :
    pair a s t ≤ ((h-a)^2+(t*h-s)^2)/2 := by
  rw [completed]
  have hp := den_pos t
  exact le_add_of_nonneg_right (by positivity)

theorem at_depth (a s t : ℝ) :
    ((depth a s t-a)^2+(t*depth a s t-s)^2)/2 = pair a s t := by
  rw [completed]
  simp

theorem depth_pos {a s t : ℝ} (ha : 1 ≤ a) (hs : -1 < s*t) : 0 < depth a s t :=
  div_pos (by linarith) (den_pos t)

theorem outer_x {h : ℝ} (hh : h ≠ 0) (M : ℝ) : h/2+h*(M/h-1/2)=M := by
  field_simp
  ring

theorem outer_y {h M : ℝ} (hh : h ≠ 0) (hm : 2*M-h ≠ 0) (t : ℝ) :
    h*t/2+h*(M/h-1/2)*(-h*t/(2*M-h))=0 := by
  field_simp
  ring

theorem pair_sum (a t : ℝ) :
    pair a 1 t + pair a (-1) t = 1 + (a^2-1)*t^2/(1+t^2) := by
  have hd := den_pos t
  unfold pair
  field_simp
  ring

theorem unique_direction {a t : ℝ} (ha : 1 < a) (ht : t ≠ 0) :
    1 < pair a 1 t + pair a (-1) t := by
  rw [pair_sum]
  have hx : 0 < a^2-1 := by nlinarith
  exact lt_add_of_pos_right _ (div_pos (mul_pos hx (sq_pos_of_ne_zero ht)) (den_pos t))

end
end DualBA
