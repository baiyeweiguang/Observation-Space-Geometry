import Coupled.Core

/-! Parallel equal-height cameras and the additive rectangle test. -/
noncomputable section
namespace Coupled
open Finset

def slice (A B D t : ℝ) := A-2*B*t+D*t^2

theorem slice_complete {D : ℝ} (hD : 0 < D) (A B t : ℝ) :
    slice A B D t = A-B^2/D+D*(t-B/D)^2 := by
  unfold slice
  field_simp
  ring

theorem slice_best {D : ℝ} (hD : 0 < D) (A B : ℝ) :
    slice A B D (max B 0/D) = A-(max B 0)^2/D := by
  rcases le_total 0 B with h|h
  · rw [max_eq_left h,slice_complete hD]
    ring
  rw [max_eq_right h]
  unfold slice
  ring

theorem slice_lower {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (A B : ℝ) :
    A-(max B 0)^2/D ≤ slice A B D t := by
  rcases le_total 0 B with h|h
  · rw [max_eq_left h,slice_complete hD]
    exact le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _))
  rw [max_eq_right h]
  unfold slice
  rw [zero_pow (by decide : 2 ≠ 0), zero_div]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h ht,mul_nonneg hD.le (sq_nonneg t)]

theorem slice_grid {D B t h : ℝ} (hD : 0 < D) (hb : 0 ≤ B)
    (hg : (t-B/D)^2 ≤ h^2/4) (A : ℝ) :
    slice A B D t ≤ A-(max B 0)^2/D + D*h^2/4 := by
  rw [max_eq_left hb, slice_complete hD]
  linarith only [mul_le_mul_of_nonneg_left hg hD.le]

theorem binary_cross {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 1) :
    x ≤ 1-(1-x)^2 := by nlinarith

theorem one_gap {A B C D u v p q eps gap : ℝ}
    (hd1 : A+u ≤ eps) (hd2 : B+v ≤ eps)
    (hc1 : gap-eps ≤ C+p) (hc2 : gap-eps ≤ D+q)
    (h : A+u+(B+v) = C+p+(D+q)) : gap ≤ 2*eps := by
  linarith

theorem additive_injection {B J : Type*} [Fintype B] [Fintype J]
    (a b : J → B → ℝ) (winner : B → J) (eps g : ℝ) (he : 2*eps < g)
    (hd : ∀ x, a (winner x) x+b (winner x) x ≤ eps)
    (hc : ∀ j x y, x ≠ y → g-eps ≤ a j x+b j y) :
    Fintype.card B ≤ Fintype.card J := by
  apply Fintype.card_le_of_injective winner
  intro x y hw
  by_contra hx
  have h := hd y
  rw [← hw] at h
  linarith only [he,hd x,h,hc (winner x) x y hx,hc (winner x) y x (Ne.symm hx)]

theorem old_diagonal {c : ℝ} (h : 3/4 ≤ c) (hu : c ≤ 1) :
    (1-c^2)/c^2 ≤ 32/9*(1-c) := by
  have hp : 0 < c := by linarith
  rw [div_le_iff₀ (by positivity : 0 < c^2)]
  have hr : 9/16 ≤ c^2 := by nlinarith
  linarith only [sq_nonneg (1-c),mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)]

theorem rotation_pair (a x y u v : ℝ) (h : x^2+y^2 = 1) (g : u^2+v^2 = 1) :
    (1-u)^2+v^2+(x-a*u)^2+(y-a*v)^2 =
    3+a^2-2*((1+a*x)*u+(a*y)*v) := by
  linarith only [h,g,congrArg (fun t : ℝ => a^2*t) g]

theorem rotation_norm (a x y : ℝ) (h : x^2+y^2 = 1) :
    (1+a*x)^2+(a*y)^2 = 1+a^2+2*a*x := by
  linarith only [congrArg (fun t : ℝ => a^2*t) h]

end Coupled
