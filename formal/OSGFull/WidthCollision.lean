import OSGFull.WidthBox
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {r n : ℕ} {x : Knots r}

def diff (x : Knots r) (i : Fin r) (s : ℝ) := bwH (move x i) s - bwH (move (-x) i) s
def curve (n : ℕ) (x : Knots r) (s : ℝ) :=
  average (family n x) s - average (family n (-x)) s

theorem curve_sum (n : ℕ) (x : Knots r) (s : ℝ) :
    curve n x s = (((n/r : ℕ):ℝ)/n) * ∑ i, diff x i s := by
  simp only [curve,average,profile_family,diff,sum_sub_distrib]
  ring

theorem diff_zero (h : x ∈ box r) (i j : Fin r) (hji : j ≠ i) :
    diff x j (edge i) - 2*diff x j (edge i + span r/2) +
      diff x j (edge i+span r) = 0 := by
  obtain ⟨ha,hb⟩ := move_bounds h j
  obtain ⟨hc,hd⟩ := move_bounds (box_neg h) j
  have hs := span_pos i
  unfold diff
  rcases lt_or_gt_of_ne hji with h₁|h₁
  · have he := edge_lt h₁
    have hf (s : ℝ) (hs' : edge i ≤ s) := bw_affine (hb.trans (he.trans hs')) (hd.trans (he.trans hs'))
    rw [hf _ le_rfl,hf _ (by linarith),hf _ (by linarith)]
    ring
  · have he := edge_lt h₁
    have hf (s : ℝ) (hs' : s ≤ edge i+span r) :
        bwH (move x j) s = 0 ∧ bwH (move (-x) j) s = 0 := by
      unfold bwH
      rw [max_eq_right (sub_nonpos.mpr (hs'.trans (he.trans ha))),
        max_eq_right (sub_nonpos.mpr (hs'.trans (he.trans hc)))]
      simp
    rw [(hf _ (by linarith : edge i ≤ _)).1,(hf _ (by linarith : edge i ≤ _)).2,
      (hf _ (by linarith : edge i+span r/2 ≤ _)).1,(hf _ (by linarith : edge i+span r/2 ≤ _)).2,
      (hf _ le_rfl).1,(hf _ le_rfl).2]
    ring

theorem second_diff (n : ℕ) (h : x ∈ box r) (i : Fin r) (hi : x i = -1) :
    curve n x (edge i) - 2*curve n x (edge i+span r/2) +
      curve n x (edge i+span r) = (((n/r : ℕ):ℝ)/n) * (span r)^2/2 := by
  simp only [curve_sum]
  rw [mul_left_comm 2,← mul_sub,← mul_add,Finset.mul_sum,
    ← sum_sub_distrib,← sum_add_distrib,sum_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => diff_zero h i j hj)]
  have hl : move x i = edge i := by simp [move,hi]
  have hr : move (-x) i = edge i+span r := by simp [move,hi];ring
  have hc := bw_cell 0 0 (edge i) (span r) (span_pos i).le (((n/r : ℕ):ℝ)/n)
  simp only [zero_mul,zero_add] at hc
  simp only [diff,hl,hr]
  linarith

def lower (r : ℕ) : ℝ := 1 / (128*(r:ℝ)^3)

theorem collision (hn : r ≤ n) (h : x ∈ box r) (i : Fin r) (hi : x i = -1)
    (z : ℝ → ℝ) {e : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, |average (family n x) s - z s| ≤ e)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, |average (family n (-x)) s - z s| ≤ e) :
    lower r ≤ e := by
  have hr := Nat.zero_lt_of_lt i.isLt
  have hh : Set.Icc (edge i) (edge i + span r) ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc (edge_bounds i).1.le (edge_bounds i).2.le
  have he := bw_collision (average (family n x)) (average (family n (-x))) z
    (edge i) (span r) (((n/r : ℕ):ℝ)/n) e (second_diff n h i hi)
    (fun s hs => hf s (hh hs)) (fun s hs => hg s (hh hs)) (span_pos i).le
  have hv := (mul_le_mul_of_nonneg_right (fraction hr hn) (sq_nonneg (span r))).trans he
  rw [show lower r = (1/(2*(r:ℝ)))*(span r)^2 /16 by unfold lower span;ring]
  linarith

end OSG.Width
