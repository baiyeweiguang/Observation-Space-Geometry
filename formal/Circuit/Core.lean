import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform value errors and their transfer to common continuations. -/
noncomputable section
namespace Circuit
variable {I X : Type*}
open Finset

theorem bounded {f : X → ℝ} (a : ℝ) (h : ∀ x, a ≤ f x) :
    BddBelow (Set.range f) := by
  refine ⟨a,?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

theorem inf_stable [Nonempty X] {f g : X → ℝ} {e : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ x, |f x-g x| ≤ e) : |iInf f-iInf g| ≤ e := by
  have a : iInf f-e ≤ iInf g := by
    apply le_ciInf
    intro x
    linarith [(abs_le.mp (h x)).2,ciInf_le hf x]
  have b : iInf g-e ≤ iInf f := by
    apply le_ciInf
    intro x
    linarith [(abs_le.mp (h x)).1,ciInf_le hg x]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem regret {f g : X → ℝ} {e q : ℝ} (h : ∀ x, |f x-g x| ≤ e)
    (x y : X) (near : g y ≤ g x+q) : f y ≤ f x+2*e+q := by
  linarith [abs_le.mp (h x),abs_le.mp (h y)]

theorem average_error [Fintype I] (w f g : I → ℝ) (e : ℝ) (hw : ∀ i, 0≤w i)
    (hs : ∑ i,w i=1) (h : ∀ i, |f i-g i|≤e) :
    |(∑ i,w i*f i)-(∑ i,w i*g i)| ≤ e := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i*f i-w i*g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*e := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = e := by rw [← sum_mul,hs,one_mul]

theorem cap_stable {x y z e : ℝ} (h : |x-y|≤e) :
    |min z x-min z y|≤e := by
  have h' := abs_le.mp h
  rw [min_def,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

end Circuit
