import ObsGeom.RayScale
import ObsGeom.SpectrumSecant
noncomputable section
namespace ObsGeom
open Finset

def skClamp (l u z : ℝ) := min u (max l z)
theorem sk_between {l u : ℝ} (hu : l ≤ u) (z : ℝ) :
    l ≤ skClamp l u z ∧ skClamp l u z ≤ u :=
  ⟨le_min hu (le_max_left _ _), min_le_left _ _⟩

theorem sk_nearest {l u y : ℝ} (hl : l ≤ y) (hu : y ≤ u) (z : ℝ) :
    (skClamp l u z-z)^2 ≤ (y-z)^2 := by
  unfold skClamp
  rcases le_total z l with h|h
  · rw [max_eq_left h,min_eq_right (hl.trans hu)]
    exact sq_le_sq' (by linarith) (by linarith)
  rw [max_eq_right h]
  rcases le_total z u with k|k
  · rw [min_eq_right k,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [min_eq_left k]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2*z-y-u by linarith)]

theorem sk_min {A l u : ℝ} (ha : 0 < A) (h : l ≤ u) (B C d : ℝ) :
    (∃ y, l ≤ y ∧ y ≤ u ∧ rsQuad A B C y ≤ d) ↔
    rsQuad A B C (skClamp l u (B/A)) ≤ d := by
  constructor
  · rintro ⟨y,hl,hu,hd⟩
    apply le_trans _ hd
    rw [rs_square ha,rs_square ha]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sk_nearest hl hu _) ha.le) _
  · intro hd
    exact ⟨_,(sk_between h _).1,(sk_between h _).2,hd⟩

def skSeries (r : ℝ) (N : ℕ) := ∑ k ∈ range (N+1), ((k:ℝ)+1)*r^k

theorem sk_remainder (r : ℝ) (N : ℕ) :
    (1-r)^2 * skSeries r N = 1 - r^(N+1)*(1+((N:ℝ)+1)*(1-r)) := by
  induction N with
  | zero => simp [skSeries]; ring
  | succ N ih =>
    unfold skSeries at *
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r (N+1)]
    ring

theorem sk_weighted_tail {r q : ℝ} (hr : 0 ≤ r) (hu : r ≤ q) (hq : q < 1) (N : ℕ) :
    0 ≤ 1 - (1-r)^2 * skSeries r N ∧
    1 - (1-r)^2 * skSeries r N ≤ q^(N+1)*((N:ℝ)+2) := by
  rw [sk_remainder,sub_sub_cancel]
  have h : 0 ≤ 1-r := by linarith
  have hn : 0 ≤ 1+((N:ℝ)+1)*(1-r) := by positivity
  refine ⟨by positivity, mul_le_mul (pow_le_pow_left₀ hr hu _) ?_ hn
    (pow_nonneg (hr.trans hu) _)⟩
  linarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity) hr]

theorem sk_depth_loss {D z N : ℝ} (hD : 0 < D) (hz : 0 < z) (k : ℕ) :
    N / D^2 * skSeries (1-z/D) k =
      (N/z^2) * (1-(1-z/D)^(k+1)*(1+((k:ℝ)+1)*(z/D))) := by
  have h := sk_remainder (1-z/D) k
  rw [sub_sub_cancel] at h
  rw [← h]
  field_simp

theorem sk_tighter (r q : ℝ) (N : ℕ) (hr : 0 ≤ r) (hu : r ≤ q) (hq : q < 1) :
    r^(N+1)*(1+((N:ℝ)+1)*(1-r)) ≤ q^(N+1)*(1+((N:ℝ)+1)*(1-q)) := by
  induction N with
  | zero =>
    push_cast
    simp only [zero_add,one_mul,pow_one]
    linarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2-q-r by linarith)]
  | succ n ih =>
    have h' := mul_nonneg (show 0 ≤ 1-r by linarith)
      (sub_nonneg.mpr (pow_le_pow_left₀ hr hu (n+2)))
    rw [pow_succ q (n+1), pow_succ r (n+1)] at h'
    have h1 := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (q:ℝ)^(n+1)*(1-q) by
      exact mul_nonneg (pow_nonneg (hr.trans hu) _) (by linarith))
    push_cast
    rw [pow_succ q (n+1),pow_succ r (n+1)]
    linarith [mul_le_mul_of_nonneg_left ih hr, mul_nonneg
      (show 0 ≤ (n:ℝ)+2 by positivity) h1]

end ObsGeom
