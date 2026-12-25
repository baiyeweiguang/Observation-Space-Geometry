import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Signed approximants, arbitrary common continuations and regrouping. -/
noncomputable section
namespace Profile
open Finset
variable {I U V : Type*}

theorem cost_lower {f : U → ℝ} {L : ℝ} (h : ∀ u, L ≤ f u) :
    BddBelow (Set.range f) := by
  refine ⟨L, ?_⟩
  rintro _ ⟨u,rfl⟩
  exact h u

theorem shifted_inf [Nonempty V] {f : U → ℝ} {g : V → ℝ} {e : ℝ}
    (hb : BddBelow (Set.range f)) (h : ∀ v, ∃ u, f u ≤ g v + e) :
    iInf f ≤ iInf g + e := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro v
  obtain ⟨u,hu⟩ := h v
  exact sub_le_iff_le_add.mpr ((ciInf_le hb u).trans hu)

theorem inf_error [Nonempty U] {f g : U → ℝ} {e : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ u, |f u-g u| ≤ e) :
    |iInf f-iInf g| ≤ e := by
  have a := shifted_inf (g:=g) (e:=e) hf (fun u => ⟨u,by linarith [abs_le.mp (h u)]⟩)
  have b := shifted_inf (g:=f) (e:=e) hg (fun u => ⟨u,by linarith [abs_le.mp (h u)]⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem join_and_hide [Nonempty U] {f g : U → ℝ} {e : ℝ}
    (hf : ∀ u, 0 ≤ f u) (h : ∀ u, |f u-g u| ≤ e) (r : U → ℝ)
    (hr : ∀ u, 0 ≤ r u) :
    |(⨅ u, f u+r u)-(⨅ u, g u+r u)| ≤ e := by
  apply inf_error (cost_lower (L:=0) (fun u => add_nonneg (hf u) (hr u)))
    (cost_lower (L:=-e) (fun u => by linarith [abs_le.mp (h u), hf u,hr u]))
  intro u
  simpa only [add_sub_add_right_eq_sub] using h u

theorem sum_envelope [Fintype I] (w f g : I → ℝ) (e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (h : ∀ i, |f i-g i| ≤ e) :
    |(∑ i, w i*f i)-(∑ i, w i*g i)| ≤ e := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i*f i-w i*g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*e := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = e := by rw [← sum_mul,hn,one_mul]

theorem objective_regret [Nonempty U] {f g : U → ℝ} {e d : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ u, |f u-g u| ≤ e) (v : U) (hv : g v ≤ iInf g + d) :
    f v ≤ iInf f + 2*e + d := by
  linarith only [hv,(abs_le.mp (h v)).2,(abs_le.mp (inf_error hf hg h)).1]

theorem merge_bounds {x y X Y a b : ℝ} (hx : |x-X| ≤ a) (hy : |y-Y| ≤ b) :
    |x+y-(X+Y)| ≤ a+b := by
  rw [show x+y-(X+Y) = (x-X)+(y-Y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

end Profile
