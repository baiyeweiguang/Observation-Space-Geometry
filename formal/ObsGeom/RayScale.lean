import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith

noncomputable section
namespace ObsGeom

def rsQuad (A B C x : ℝ) := A*x^2 - 2*B*x + C
def rsVal (A B C : ℝ) := C - (max B 0)^2/A

theorem rs_square {A : ℝ} (ha : 0 < A) (B C x : ℝ) :
    rsQuad A B C x = C-B^2/A+A*(x-B/A)^2 := by
  unfold rsQuad
  field_simp
  ring

theorem rs_bound {A B C x : ℝ} (ha : 0 < A) (hx : 0 < x) :
    rsVal A B C ≤ rsQuad A B C x := by
  unfold rsVal
  rcases le_total 0 B with h|h
  · rw [max_eq_left h,rs_square ha]
    exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  · rw [max_eq_right h]
    unfold rsQuad
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    linarith [mul_nonneg ha.le (sq_nonneg x),mul_nonpos_of_nonpos_of_nonneg h hx.le]

theorem rs_near {A B C d : ℝ} (ha : 0 < A) (hd : rsVal A B C < d) :
    ∃ x, 0 < x ∧ rsQuad A B C x < d := by
  unfold rsVal at hd
  rcases lt_or_ge 0 B with h|h
  · rw [max_eq_left h.le] at hd
    refine ⟨B/A,div_pos h ha,?_⟩
    rw [rs_square ha]
    simpa using hd
  · rw [max_eq_right h] at hd
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hd
    have e : 0 < A-2*B := by linarith
    obtain ⟨x,hx,hu⟩ := exists_between
      (lt_min (show (0:ℝ) < 1 by norm_num) (div_pos (sub_pos.mpr hd) e))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
    have hv := (lt_div_iff₀ e).mp h2
    have hw := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 hx) ha
    refine ⟨x,hx,?_⟩
    unfold rsQuad
    linarith

theorem rs_scale {A : ℝ} (ha : 0 < A) (B C d : ℝ) :
    (∃ x, 0 < x ∧ rsQuad A B C x < d) ↔ rsVal A B C < d := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact (rs_bound ha hx).trans_lt h
  · exact rs_near ha

theorem rs_attain {A : ℝ} (ha : 0 < A) (B C : ℝ) :
    (∃ x, 0 < x ∧ rsQuad A B C x = rsVal A B C) ↔ 0 < B := by
  constructor
  · rintro ⟨x,hx,h⟩
    by_contra! hn
    unfold rsVal rsQuad at h
    rw [max_eq_right hn] at h
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at h
    linarith [mul_pos ha (pow_pos hx 2),mul_nonpos_of_nonpos_of_nonneg hn hx.le]
  · intro h
    refine ⟨B/A,div_pos h ha,?_⟩
    rw [rs_square ha,rsVal,max_eq_left h.le]
    simp

theorem rs_expand (a b c d e f x : ℝ) :
    (x*a-b)^2+(x*c-d)^2+(x*e-f)^2 =
    rsQuad (a^2+c^2+e^2) (a*b+c*d+e*f) (b^2+d^2+f^2) x := by
  unfold rsQuad
  ring

theorem rs_cauchy (a b c d e f : ℝ) :
    (a*b+c*d+e*f)^2 ≤ (a^2+c^2+e^2)*(b^2+d^2+f^2) := by
  linarith [sq_nonneg (a*d-c*b),sq_nonneg (a*f-e*b),sq_nonneg (c*f-e*d)]

end ObsGeom
