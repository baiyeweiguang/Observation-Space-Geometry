import ObsGeom.BoundaryCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace ObsGeom

/-- One observation pair, translated so the first target coordinate is -d. -/
def bhErr (d l x : ℝ) := (x + d)^2 + (l*x - (2-d))^2

theorem bh_ray {u v s z : ℝ} (hz : 1 < z) :
    (z-1)*v = z*u-s ↔ v-s = (z/(z-1))*(u-s) := by
  have h : z-1 ≠ 0 := by linarith
  rw [div_mul_eq_mul_div, eq_div_iff h]
  constructor <;> intro e <;> linarith

theorem bh_depth {l : ℝ} (hl : 1 < l) :
    1 < l/(l-1) ∧ (l/(l-1))/(l/(l-1)-1) = l := by
  have h : 0 < l-1 := by linarith
  have e : 1 < l/(l-1) := (lt_div_iff₀ h).mpr (by linarith)
  refine ⟨e, (div_eq_iff (show l/(l-1)-1 ≠ 0 by linarith)).mpr ?_⟩
  field_simp
  ring

theorem bh_square (d l x : ℝ) :
    (1+l^2) * bhErr d l x =
      ((1+l^2)*x + d - l*(2-d))^2 + (2+(l-1)*d)^2 := by
  unfold bhErr
  ring

theorem bh_free {d : ℝ} (hd : d < 0) :
    ∃ l x, 1 < l ∧ bhErr d l x = 0 := by
  refine ⟨1 + 2/(-d), -d, ?_, ?_⟩
  · have hh : 0 < 2/(-d) := div_pos (by norm_num) (by linarith)
    linarith
  · have h : d ≠ 0 := ne_of_lt hd
    unfold bhErr
    field_simp
    ring

theorem bh_strict {d l : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) (hl : 1 < l) (x : ℝ) :
    d^2 < bhErr d l x := by
  have hp : 0 < 1+l^2 := by positivity
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [bh_square]
  have hn := mul_nonneg (mul_nonneg (show 0 ≤ l-1 by linarith) hd)
    (show 0 ≤ 2-d by linarith)
  linarith [sq_nonneg ((1+l^2)*x+d-l*(2-d)), mul_nonneg hd (show 0 ≤ 1-d by linarith)]

/-- Finite realization with the second residual exactly zero. -/
theorem bh_near {d e : ℝ} (hu : d ≤ 1) (he : 0 < e) :
    ∃ l x, 1 < l ∧ bhErr d l x < d^2 + e := by
  obtain ⟨x,hx,ht⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < e / 3 by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
  refine ⟨(2-d)/x,x,(lt_div_iff₀ hx).mpr (by linarith),?_⟩
  unfold bhErr
  rw [div_mul_cancel₀ _ hx.ne']
  linarith [mul_lt_mul_of_pos_right h1 hx, mul_le_mul_of_nonneg_right hu hx.le]

/-- The infimum as a strict threshold predicate, with no limit hypotheses. -/
theorem bh_value {d : ℝ} (hu : d ≤ 1) (t : ℝ) :
    (∃ l x, 1 < l ∧ bhErr d l x < t) ↔ (max d 0)^2 < t := by
  rcases lt_or_ge d 0 with hd|hd
  · rw [max_eq_right hd.le,zero_pow (by decide : 2 ≠ 0)]
    obtain ⟨l,x,hl,hx⟩ := bh_free hd
    constructor
    · rintro ⟨k,y,_,hy⟩
      exact lt_of_le_of_lt (show 0 ≤ bhErr d k y by unfold bhErr; positivity) hy
    · intro h
      exact ⟨l,x,hl,hx ▸ h⟩
  · rw [max_eq_left hd]
    constructor
    · rintro ⟨k,y,hk,hy⟩
      exact (bh_strict hd hu hk y).trans hy
    · intro h
      obtain ⟨l,x,hl,hx⟩ := bh_near hu (sub_pos.mpr h)
      exact ⟨l,x,hl,by linarith⟩

/-- A compactified limiting epipolar relation. -/
theorem bh_limit {a b r u v s p : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h1 : a+b = 1) (h2 : a-b = r) (hx : a*u-b*v = r*s)
    (hd : s-p ≤ 1) :
    (max (s-p) 0)^2 ≤ (u-p)^2+(v-(p+2))^2 := by
  rcases lt_or_ge (s-p) 0 with hneg|hpos
  · rw [max_eq_right hneg.le,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left hpos]
  by_cases hr0 : r = 0
  · have e : a = 1/2 := by linarith
    have f : b = 1/2 := by linarith
    rw [e,f,hr0,zero_mul] at hx
    have ev : u = v := by linarith
    rw [ev]
    linarith [sq_nonneg (v-p-1),mul_nonneg hpos (show 0 ≤ 1-(s-p) by linarith)]
  by_cases hb0 : b = 0
  · have e : a = 1 := by linarith
    have f : r = 1 := by linarith
    rw [e,f,hb0,zero_mul] at hx
    have ev : u = s := by linarith
    rw [ev]
    linarith [sq_nonneg (v-(p+2))]
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hl : 1 < a/b := (lt_div_iff₀ hb').mpr (by linarith)
  have hey : (a/b)*(u-s) = v-s := by
    rw [div_mul_eq_mul_div,div_eq_iff hb0]
    rw [← h2] at hx
    linarith
  have hs := bh_strict hpos hd hl (u-s)
  unfold bhErr at hs
  rw [hey] at hs
  linarith

end ObsGeom
