import OSGFull.ProbeWorld
open Matrix Module ObsGeom Filter Finset
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type} [Fintype C] [Fintype P]

def landCost (x y : LandObs) := ∑ b, ∑ k, (x b k - y b k)^2

def total (x y : Measurements C P) :=
  cost x.1 y.1 + (∑ i, ∑ b, cost (x.2.1 i b) (y.2.1 i b)) +
  ∑ j, landCost (x.2.2 j) (y.2.2 j)

theorem cost_ge (x y : Image) : 0 ≤ cost x y := by
  unfold cost
  positivity

theorem land_ge (x y : LandObs) : 0 ≤ landCost x y := by
  unfold landCost
  positivity

theorem land_limit {x : ℕ → LandObs} {y : LandObs}
    (h : Tendsto (fun n => landCost (x n) y) atTop (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun k => ?_
  have he (n) : (x n b k - y b k)^2 ≤ landCost (x n) y := by
    let f := fun j l => (x n j l-y j l)^2
    apply le_trans (single_le_sum (f := f b) (fun _ _ => sq_nonneg _) (mem_univ k))
    exact single_le_sum (f := fun j => ∑ l, f j l)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ b)
  have hs := (squeeze_zero (fun n => sq_nonneg (x n b k - y b k)) he h).sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hs

theorem total_limit {x : ℕ → Measurements C P} {y : Measurements C P}
    (h : Tendsto (fun n => total (x n) y) atTop (𝓝 0)) : Tendsto x atTop (𝓝 y) := by
  let a (n : ℕ) := cost (x n).1 y.1
  let b (n : ℕ) (i : C) (j : Bool) := cost ((x n).2.1 i j) (y.2.1 i j)
  let c (n : ℕ) (j : P) := landCost ((x n).2.2 j) (y.2.2 j)
  have ha (n : ℕ) : 0 ≤ a n := cost_ge _ _
  have hb (n : ℕ) (i : C) : 0 ≤ ∑ j, b n i j := sum_nonneg fun _ _ => cost_ge _ _
  have hB (n : ℕ) : 0 ≤ ∑ i, ∑ j, b n i j := sum_nonneg fun i _ => hb n i
  have hc (n : ℕ) : 0 ≤ ∑ j, c n j := sum_nonneg fun _ _ => land_ge _ _
  have ht : Tendsto (fun n => a n + (∑ i, ∑ j, b n i j) + ∑ j, c n j) atTop (𝓝 0) := h
  have hl := squeeze_zero ha (fun n => le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (hB n)) (hc n)) ht
  have hm (i : C) (j : Bool) : Tendsto (fun n => b n i j) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => show 0 ≤ b n i j from cost_ge _ _) _ ht
    intro n
    apply le_add_of_le_of_nonneg _ (hc n)
    apply le_add_of_nonneg_of_le (ha n)
    exact le_trans (single_le_sum (f := b n i) (fun _ _ => cost_ge _ _) (mem_univ j))
      (single_le_sum (f := fun k => ∑ l, b n k l) (fun k _ => hb n k) (mem_univ i))
  have hp (j : P) : Tendsto (fun n => c n j) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => show 0 ≤ c n j from land_ge _ _) _ ht
    intro n
    exact le_add_of_nonneg_of_le (add_nonneg (ha n) (hB n))
      (single_le_sum (f := c n) (fun _ _ => land_ge _ _) (mem_univ j))
  have h1 := cost_limit (y := fun n => (x n).1) (z := y.1) hl
  have h2 : Tendsto (fun n => (x n).2.1) atTop (𝓝 y.2.1) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => cost_limit (hm i j)
  have h3 : Tendsto (fun n => (x n).2.2) atTop (𝓝 y.2.2) :=
    tendsto_pi_nhds.mpr fun j => land_limit (hp j)
  exact h1.prodMk_nhds (h2.prodMk_nhds h3)

end OSG.Probe
