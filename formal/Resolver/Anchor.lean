import Resolver.Core
namespace Resolver

theorem anchor_x (l m r x h : ℝ) :
    (x+h-l)^2+(x-m)^2+(x-h-r)^2 =
    3*(x-(l+m+r)/3)^2 + 2*(h-(l-r)/2)^2 + (l-2*m+r)^2/6 := by ring

theorem anchor_y (l m r y : ℝ) :
    (y-l)^2+(y-m)^2+(y-r)^2 =
    3*(y-(l+m+r)/3)^2+(l-2*m+r)^2/6+(l-r)^2/2 := by ring

theorem contrast_x (l r : ℝ) :
    l^2+r^2-(l+r)^2/3-(l-r)^2/2 = (l+r)^2/6 := by ring

theorem contrast_y (l r : ℝ) :
    l^2+r^2-(l+r)^2/3 = (l+r)^2/6+(l-r)^2/2 := by ring

theorem sum_is_zero {v w t : ℝ} (h : v^2/6+w^2/6+t^2/2=0) :
    v=0 ∧ w=0 ∧ t=0 := by
  have i : v^2=0 := by nlinarith
  have j : w^2=0 := by nlinarith
  have k : t^2=0 := by nlinarith
  exact ⟨sq_eq_zero_iff.mp i,sq_eq_zero_iff.mp j,sq_eq_zero_iff.mp k⟩

theorem reduce {P a c f g x y : ℝ} (hp : P ≠ 0)
    (h : a*x+c*y=f) (k : c*x+P*y=g) :
    (a-c^2/P)*x=f-c*g/P := by
  field_simp
  linear_combination P*h-c*k

theorem recover {P a c f g x : ℝ} (hp : P ≠ 0)
    (h : (a-c^2/P)*x=f-c*g/P) :
    a*x+c*((g-c*x)/P)=f ∧ c*x+P*((g-c*x)/P)=g := by
  field_simp at h
  constructor
  · field_simp
    linarith
  · field_simp
    ring

theorem price_cancel {a b l r p : ℝ} (h : (a+b)*p=l-r) :
    l-a*p=r+b*p := by linarith

theorem price_motion {a b l r p : ℝ} (h : (a+b)*p=a*l-b*r) :
    a*(l-p)=b*(r+p) := by linarith

theorem lift_order {A x r : ℝ} (ha : A ≠ 0) (h : x = -r/A) :
    A*x+r=0 := by
  rw [h]
  field_simp
  ring
end Resolver
