import OSGFull.ChainPolyVarCut
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
open Filter Finset
open scoped Topology
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type} [∀ i, Fintype (ι i)]
variable [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]

omit [∀ i, Fintype (ι i)] [∀ j, NormedSpace ℝ (Z j)] in
theorem cut_difference (i : Node T) (w a : Plan ι Z) :
    w-a = (cut i w a-a) + (cut i a w-a) := by
  apply Prod.ext
  · funext j
    simp only [Prod.fst_add,Prod.fst_sub,Pi.add_apply,Pi.sub_apply,cut]
    split <;> simp
  · funext j
    simp only [Prod.snd_add,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,cut]
    split <;> simp

omit [∀ j, NormedSpace ℝ (Z j)] in
theorem split_norm (i : Node T) (w a : Plan ι Z) :
    ‖w-a‖^2 ≤ 2 * (‖cut i w a-a‖^2 + ‖cut i a w-a‖^2) := by
  let x := cut i w a-a
  let y := cut i a w-a
  calc
    _ = ‖x+y‖^2 := by rw [cut_difference i w a]
    _ ≤ (‖x‖+‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by
      change (‖x‖+‖y‖)^2 ≤ 2*(‖x‖^2+‖y‖^2)
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [∀ j, NormedSpace ℝ (Z j)] in
theorem coupled_growth (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (G : Stage ι Z) (i : Node T) (a : Plan ι Z) (ha : a ∈ domain K S)
    (c : ℝ) (hc : 0 < c) (hg : ∀ w ∈ domain K S, cost G a + c * ‖w-a‖^2 ≤ cost G w)
    (w : Plan ι Z) (hw : w ∈ domain K S) :
    coupled G i a (a.1 i,a) + (c/2) * ‖w-a‖^2 ≤ coupled G i a (a.1 i,w) := by
  have h₁ := hg _ (cut_mem i hw ha)
  have h₂ := hg _ (cut_mem i ha hw)
  have he := mul_le_mul_of_nonneg_left (split_norm i w a) hc.le
  rw [cut_cost] at h₁
  rw [coupled_at,coupled]
  linarith

theorem replace_smooth (i : Node T) (z : V (ι i) × Plan ι Z) :
    ContDiffAt ℝ 2 (fun u : V (ι i) × Plan ι Z => replace u.2 i u.1) z := by
  unfold replace
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro j
    by_cases e : j = i
    · subst j; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]
      have h : ContDiffAt ℝ 2 (fun u : V (ι i) × Plan ι Z => u.2.1) z := by fun_prop
      exact contDiffAt_pi.mp h j
  · fun_prop

theorem cut_smooth (i : Node T) (a : Plan ι Z) (z : V (ι i) × Plan ι Z) :
    ContDiffAt ℝ 2 (fun u : V (ι i) × Plan ι Z => cut i a u.2) z := by
  unfold cut
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro j
    by_cases e : j.val < i.val
    · simp only [if_pos e]; fun_prop
    · simp only [if_neg e]
      have h : ContDiffAt ℝ 2 (fun u : V (ι i) × Plan ι Z => u.2.1) z := by fun_prop
      exact contDiffAt_pi.mp h j
  · apply contDiffAt_pi.mpr
    intro j
    by_cases e : j.val < i.val
    · simp only [if_pos e]; fun_prop
    · simp only [if_neg e]
      have h : ContDiffAt ℝ 2 (fun u : V (ι i) × Plan ι Z => u.2.2) z := by fun_prop
      exact contDiffAt_pi.mp h j

theorem coupled_smooth (G : Stage ι Z) (i : Node T) (a : Plan ι Z)
    (hs : ∀ j, ContDiffAt ℝ 2 (fun w => entry G w j) a) :
    ContDiffAt ℝ 2 (coupled G i a) (a.1 i,a) := by
  have hp : ContDiffAt ℝ 2 (before G i) a := by
    apply ContDiffAt.sum
    intro j _
    by_cases h : j.val < i.val
    · simp only [if_pos h]; exact hs _
    · simp only [if_neg h]; exact contDiffAt_const
  have hc : ContDiffAt ℝ 2 (cost G) a := ContDiffAt.sum fun j _ => hs j
  have hr : replace a i (a.1 i) = a := by simp [replace]
  apply ContDiffAt.add
  · exact ContDiffAt.comp (g := before G i) (f := fun u : V (ι i) × Plan ι Z => replace u.2 i u.1) (a.1 i,a) (by simpa [hr] using hp) (replace_smooth i _)
  exact ContDiffAt.comp (g := cost G) (f := fun u : V (ι i) × Plan ι Z => cut i a u.2) (a.1 i,a) (by simpa [cut_self] using hc) (cut_smooth i a _)

theorem coupled_continuous (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (G : Stage ι Z) (i : Node T) (a : Plan ι Z) (ha : a ∈ domain K S)
    (hc : ∀ j, ContinuousOn (fun w => entry G w j) (domain K S)) :
    ContinuousOn (coupled G i a) (K i ×ˢ domain K S) := by
  have hp : Continuous (fun z : V (ι i) × Plan ι Z => replace z.2 i z.1) :=
    continuous_iff_continuousAt.mpr fun z => (replace_smooth i z).continuousAt
  have ht : Continuous (fun z : V (ι i) × Plan ι Z => cut i a z.2) :=
    continuous_iff_continuousAt.mpr fun z => (cut_smooth i a z).continuousAt
  have hg : ContinuousOn (cost G) (domain K S) := continuousOn_finset_sum _ fun j _ => hc j
  exact ((before_continuous K S G hc i).comp hp.continuousOn
    (fun z hz => (replace_mem K S z.2 hz.2 i z.1 hz.1).1)).add
      (hg.comp ht.continuousOn (fun _ hz => cut_mem i ha hz.2))

end OSG.ChainPolyVar
