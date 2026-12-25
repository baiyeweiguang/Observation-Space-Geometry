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

/-! Calculus of bounded-below real profiles. No minimizer is assumed. -/
noncomputable section
namespace Regional
open Finset

variable {A B : Type*}

def NN (f : A → ℝ) : Prop := ∀ a, 0 ≤ f a

theorem below {f : A → ℝ} (hf : NN f) : BddBelow (Set.range f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a,rfl⟩
  exact hf a

theorem trial {f : A → ℝ} (hf : NN f) (a : A) : iInf f ≤ f a :=
  ciInf_le (below hf) a

theorem trial_nn [Nonempty A] {f : A → ℝ} (hf : NN f) : 0 ≤ iInf f :=
  le_ciInf hf

theorem compare [Nonempty B] {f : A → ℝ} {g : B → ℝ}
    (hf : NN f) {e : ℝ} (h : ∀ b, ∃ a, f a ≤ g b + e) :
    iInf f ≤ iInf g + e := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro b
  obtain ⟨a,ha⟩ := h b
  exact sub_le_iff_le_add.mpr ((trial hf a).trans ha)

theorem hide_error [Nonempty A] {f g : A → ℝ} (hf : NN f) (hg : NN g)
    {e : ℝ} (h : ∀ a, |f a-g a| ≤ e) : |iInf f-iInf g| ≤ e := by
  have u := compare (g := g) (e := e) hf (fun a => ⟨a,by linarith [(abs_le.mp (h a)).2]⟩)
  have v := compare (g := f) (e := e) hg (fun a => ⟨a,by linarith [(abs_le.mp (h a)).1]⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem inf_pair [Nonempty A] [Nonempty B] {f : A → ℝ} {g : B → ℝ}
    (hf : NN f) (hg : NN g) :
    (⨅ p : A × B, f p.1 + g p.2) = iInf f + iInf g := by
  let h : A × B → ℝ := fun p => f p.1 + g p.2
  have hn : NN h := fun p => add_nonneg (hf p.1) (hg p.2)
  apply le_antisymm
  · change iInf h ≤ _
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro a
    rw [sub_le_iff_le_add, add_comm]
    apply sub_le_iff_le_add.mp
    apply le_ciInf
    intro b
    have bnd : iInf h ≤ f a + g b := trial hn (a,b)
    linarith
  · exact le_ciInf fun p => add_le_add (trial hf p.1) (trial hg p.2)

theorem flatten [Nonempty A] [Nonempty B] (f : A → B → ℝ)
    (hf : ∀ a, NN (f a)) :
    (⨅ p : A × B, f p.1 p.2) = ⨅ a, ⨅ b, f a b := by
  have hn : NN (fun p : A × B => f p.1 p.2) := fun p => hf p.1 p.2
  have hg : NN (fun a => iInf (f a)) := fun a => trial_nn (hf a)
  apply le_antisymm
  · exact le_ciInf fun a => le_ciInf fun b => trial hn (a,b)
  · exact le_ciInf fun p => (trial hg p.1).trans (trial (hf p.1) p.2)

theorem weighted_error {I : Type*} [Fintype I] (w f g e : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |f i - g i| ≤ e i) :
    |(∑ i, w i * f i) - ∑ i, w i * g i| ≤ ∑ i, w i * e i := by
  rw [← sum_sub_distrib]
  apply abs_le.mpr
  constructor
  · rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_sub, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 (hw i)
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 (hw i)

theorem merge_error {a b u v e f : ℝ} (h : |a-b| ≤ e) (g : |u-v| ≤ f) :
    |a+u-(b+v)| ≤ e+f := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨g₁,g₂⟩ := abs_le.mp g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem continuation [Nonempty A] {f g h : A → ℝ} (hf : NN f) (hg : NN g)
    (hh : NN h) {e : ℝ} (he : ∀ a, |f a - g a| ≤ e) :
    |(⨅ a, f a+h a) - ⨅ a, g a+h a| ≤ e := by
  apply hide_error (fun a => add_nonneg (hf a) (hh a)) (fun a => add_nonneg (hg a) (hh a))
  intro a
  simpa only [add_sub_add_right_eq_sub] using he a

end Regional
