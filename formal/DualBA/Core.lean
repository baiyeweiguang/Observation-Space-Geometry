import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DualBA
noncomputable section
variable {A : Type*}

def floorAt (f : A → ℝ) (l : ℝ) : Prop := ∀ x, l ≤ f x

theorem sum_floor {n : ℕ} (f l p : ℕ → ℝ)
    (h : ∀ i < n, l i ≤ f i + p i - p (i+1)) :
    ∑ i ∈ Finset.range n, l i ≤ (∑ i ∈ Finset.range n, f i) + p 0 - p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

theorem weak {n : ℕ} (f l p : ℕ → ℝ) (h0 : p 0 = 0) (hn : p n = 0)
    (h : ∀ i < n, l i ≤ f i + p i - p (i+1)) :
    ∑ i ∈ Finset.range n, l i ≤ ∑ i ∈ Finset.range n, f i := by
  simpa [h0,hn] using sum_floor f l p h

theorem concave_floor {f g : A → ℝ} {l m t : ℝ}
    (a : floorAt f l) (b : floorAt g m) (ht : 0 ≤ t) (hu : t ≤ 1) :
    floorAt (fun x => t*f x+(1-t)*g x) (t*l+(1-t)*m) :=
  fun x => add_le_add (mul_le_mul_of_nonneg_left (a x) ht)
    (mul_le_mul_of_nonneg_left (b x) (sub_nonneg.mpr hu))

theorem osc_control {f : A → A → ℝ} {p q : A → ℝ} {l k : ℝ}
    (h : ∀ x y, l ≤ f x y + p x - q y)
    (upper : ∀ x y, f x y ≤ k) (u v : A) : l ≤ k + p u - q v := by
  linarith [h u v,upper u v]

theorem bellman {c x y : ℝ} (h : y ≤ x + c) : 0 ≤ c + x - y := by linarith

theorem cost_sandwich {l u d opt : ℝ} (hd : l ≤ d) (hw : d ≤ opt) (hu : opt ≤ u) :
    0 ≤ opt - d ∧ opt - d ≤ u-l ∧ u-opt ≤ u-l := by
  constructor
  · linarith
  constructor <;> linarith

end
end DualBA
