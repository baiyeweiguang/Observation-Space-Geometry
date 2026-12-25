import Profile.Core

/-! The four-camera crossing, its transversality, and the finite difference test. -/
noncomputable section
namespace Profile

def pair (X Y z t a : ℝ) :=
  ((X+t)/z-a)^2+((X-t)/z+a)^2+2*(Y/z)^2

theorem eliminate_pair (X Y z t a : ℝ) :
    pair X Y z t a = 2*(t/z-a)^2+2*((X/z)^2+(Y/z)^2) := by
  unfold pair
  rw [add_div,sub_div]
  ring

def cross (t w z : ℝ) :=
  (((1+t)/(1+z)-13/6-w)^2+((1-t)/(1-z)-13/6+w)^2)/2

theorem exact_wells {z : ℝ} (hl : -1 < z) (hr : z < 1) :
    cross 0 0 z = 2*(1/(1-z^2)-4/3)^2+41/36 := by
  have hp : 0 < 1+z := by linarith
  have hm : 0 < 1-z := by linarith
  unfold cross
  rw [show 1-z^2 = (1+z)*(1-z) by ring]
  field_simp
  ring

theorem two_wells {z : ℝ} (hl : -1 < z) (hr : z < 1) :
    41/36 ≤ cross 0 0 z ∧ (cross 0 0 z = 41/36 ↔ z = 1/2 ∨ z = -1/2) := by
  rw [exact_wells hl hr]
  constructor
  · linarith [sq_nonneg (1/(1-z^2)-4/3)]
  constructor
  · intro h
    have hm : 0 < 1-z^2 := by nlinarith
    have hv : 1/(1-z^2) = 4/3 := by nlinarith [sq_nonneg (1/(1-z^2)-4/3)]
    field_simp at hv
    have : (z-1/2)*(z+1/2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h'|h'
    · left
      linarith
    · right
      linarith
  rintro (rfl|rfl) <;> norm_num

theorem slope_difference (t w : ℝ) :
    cross t w (1/2) - cross t w (-1/2) = -4/3*t+8/3*w := by
  unfold cross
  ring

theorem slope_single (t w : ℝ) :
    cross t w (1/2) = 41/36-2/3*t+4/3*w+((2/3*t-w)^2+(2*t-w)^2)/2 := by
  unfold cross
  ring

theorem test_separation {a b c A B C h j m L e : ℝ}
    (hl : a-2*b+c ≤ -(j*h*m)+L*h^2) (hr : -L*h^2 ≤ A-2*B+C)
    (hs : 4*L*h^2 ≤ j*h*m)
    (ha : |a-A| ≤ e) (hb : |b-B| ≤ e) (hc : |c-C| ≤ e) :
    j*h*m/8 ≤ e := by
  linarith [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]

theorem distinct_codes {x y c e d : ℝ} (hx : |x-c| ≤ e) (hy : |y-c| ≤ e)
    (hs : |x-y| ≥ d) (he : 2*e < d) : False := by
  have h : |x-y| ≤ 2*e := abs_le.mpr ⟨by linarith [abs_le.mp hx, abs_le.mp hy],
    by linarith [abs_le.mp hx, abs_le.mp hy]⟩
  linarith

theorem disparities {z t : ℝ} (hl : -1 < z) (hr : z < 1) (ht : -1 < t) (hs : t < 1) :
    let x := (1+t)/(1+z)-(1+t)/2
    let y := (1-t)/(1-z)-(1-t)/2
    0 < x ∧ 0 < y ∧ 4*x*y = 1-t^2 := by
  have hp : 0 < 1+z := by linarith
  have hm : 0 < 1-z := by linarith
  have h1 : 0 < 1+t := by linarith
  have h2 : 0 < 1-t := by linarith
  dsimp
  rw [show (1+t)/(1+z)-(1+t)/2 = (1+t)*(1-z)/(2*(1+z)) by field_simp;ring,
      show (1-t)/(1-z)-(1-t)/2 = (1-t)*(1+z)/(2*(1-z)) by field_simp;ring]
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  ring

theorem hyperbola_loss (x y t w : ℝ) (h : 4*x*y=1-t^2) :
    ((x+(1+t)/2-13/6-w)^2+(y+(1-t)/2-13/6+w)^2)/2 =
    (x+y-5/3)^2/2+41/36+t^2/4+(w-t/2)^2-(w-t/2)*(x-y) := by
  linarith

theorem hyperbola_sign (x y t : ℝ) (h : 4*x*y=1-t^2) :
    (x-y)^2=(x+y)^2-1+t^2 := by
  linarith

theorem jump_floor {t D : ℝ} (h : D^2=(5/3:ℝ)^2-1+t^2) (hp : 0 ≤ D) :
    4/3 ≤ D := by
  nlinarith [sq_nonneg t]

theorem packing_constant {P : ℝ} (hP : 0 < P) :
    let h := 1/(32*P)
    4*2*h^2 ≤ (4/3)*h*(1/P) ∧ (4/3)*h*(1/P)/8 = 1/(192*P^2) := by
  dsimp
  constructor
  · field_simp
    norm_num
  · field_simp
    ring

end Profile
