import OSGFull.WidthCuts
import OSGFull.WidthPiece
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n K : ℕ} {x : Knots n}

def first (x : Knots n) (K j : ℕ) := ∑ i, mass x K j i * x i
def second (x : Knots n) (K j : ℕ) := ∑ i, mass x K j i * (x i)^2
def approx (x : Knots n) (K j : ℕ) (s : ℝ) :=
  let l := loc x K j
  let r := loc x K (j+1)
  decode l r (2/(K:ℝ) - (r-l)) (first x K j) (second x K j) s

def err (x : Knots n) (K j : ℕ) (s : ℝ) :=
  bwCost univ (mass x K j) x s - approx x K j s

def upper (K : ℕ) := 32 / (27*(K:ℝ)^3)

theorem err_bound (h : Monotone x) (K j : ℕ) (s : ℝ) :
    (err x K j s ≠ 0 → loc x K j < s ∧ s < loc x K (j+1)) ∧ |err x K j s| ≤ upper K := by
  have hl := loc_mono h K (Nat.le_succ j)
  have hm := mass_span x K j
  have hu := one_piece (mass x K j) x _ _ s hl (mass_nonneg x K j) (mass_support h K j)
  have he : 2/(K:ℝ) - (loc x K (j+1) - loc x K j) = ∑ i, mass x K j i := by linarith
  simp only [err,approx,he]
  refine ⟨hu.1,hu.2.trans ?_⟩
  have h₀ := sum_nonneg (s := univ) fun i _ => mass_nonneg x K j i
  have h₁ := bw_mass_span h₀ (sub_nonneg.mpr hl) hm
  rw [show upper K = 4*(2/(K:ℝ))^3/27 by unfold upper;ring]
  linarith

theorem sum_error (h : Monotone x) (K : ℕ) (s : ℝ) :
    |∑ j : Fin K, err x K j.val s| ≤ upper K := by
  by_cases hh : ∀ j : Fin K, err x K j.val s = 0
  · rw [sum_eq_zero (fun j _ => hh j),abs_zero]
    unfold upper;positivity
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · exact (err_bound h K j s).2
  intro i _ hi
  by_contra hv
  obtain ⟨a,b⟩ := (err_bound h K j s).1 hj
  obtain ⟨c,d⟩ := (err_bound h K i s).1 hv
  rcases lt_or_gt_of_ne hi with hij|hji
  · exact (not_lt.mpr (loc_mono h K (show i.val+1 ≤ j.val from hij))) (a.trans d)
  · exact (not_lt.mpr (loc_mono h K (show j.val+1 ≤ i.val from hji))) (c.trans b)

def average (x : Knots n) (s : ℝ) := Hinge.profile x s / n

theorem pieces_total (hx : admissible x) (hk : 0 < K) (s : ℝ) :
    (∑ j : Fin K, bwCost univ (mass x K j.val) x s) = average x s := by
  simp only [bwCost]
  rw [sum_comm]
  simp only [← Finset.sum_mul,mass_total hx hk]
  rw [← Finset.mul_sum,unit,one_div,inv_mul_eq_div]
  rfl

theorem approximation (h : Monotone x) (hx : admissible x) (hk : 0 < K) (s : ℝ) :
    |average x s - ∑ j : Fin K, approx x K j.val s| ≤ upper K := by
  have he := sum_error h K s
  simp only [err,sum_sub_distrib,pieces_total hx hk] at he
  exact he
end OSG.Width
