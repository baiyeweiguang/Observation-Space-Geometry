import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Ring

namespace Observable
noncomputable section
variable {X Y H A U V : Type*}

def sameTests (J : X → H → ℝ) (x z : X) := ∀ h,J x h=J z h

def sufficient (q : X → Y) (J : X → H → ℝ) :=
  ∀ x z, q x=q z → sameTests J x z

theorem factor_query (q : X → Y) (J : X → H → ℝ) (s : Y → X)
    (hs : ∀ y, q (s y)=y) (hf : sufficient q J) :
    ∃ g : Y → H → ℝ, ∀ x h, J x h=g (q x) h :=
  ⟨fun y h => J (s y) h,fun x h => hf x _ (hs (q x)).symm h⟩

theorem complete_tests (q : X → Y) (J : X → H → ℝ) (hf : sufficient q J)
    (ht : ∀ x z, q x≠q z → ∃ h, J x h=0 ∧ 0<J z h) (x z : X) :
    sameTests J x z ↔ q x=q z := by
  refine ⟨?_,hf x z⟩
  intro h
  by_contra he
  obtain ⟨k,u,v⟩ := ht x z he
  linarith [h k]

theorem minimal_coordinates (q : X → Y) (r : X → A) (J : X → H → ℝ)
    (hf : sufficient q J) (hr : sufficient r J)
    (ht : ∀ x z, q x≠q z → ∃ h, J x h=0 ∧ 0<J z h)
    (x z : X) (h : r x=r z) : q x=q z :=
  (complete_tests q J hf ht x z).mp (hr x z h)

def lower (f : U → ℝ) (m : ℝ) :=
  (∀ u, m≤f u) ∧ ∀ a, (∀ u,a≤f u) → a≤m

theorem transport_inf (f : U → ℝ) (g : V → ℝ) (a b : ℝ)
    (hf : lower f a) (hg : lower g b)
    (h : ∀ u,∃ v,g v≤f u) (k : ∀ v,∃ u,f u≤g v) : a=b := by
  apply le_antisymm
  · apply hg.2
    intro v
    obtain ⟨u,t⟩ := k v
    exact (hf.1 u).trans t
  · apply hf.2
    intro u
    obtain ⟨v,t⟩ := h u
    exact (hg.1 v).trans t

theorem union_coordinate (q : X → Y) (r : X → A) (x z : X) :
    (q x,r x)=(q z,r z) ↔ q x=q z ∧ r x=r z := by simp

theorem normalized_ray {s : ℝ} (hs : 0<s) (u z : ℝ) : (s*u)/(s*z)=u/z :=
  mul_div_mul_left _ _ hs.ne'

theorem visible_ray {s : ℝ} (hs : 0<s) (z : ℝ) : 0<s*z ↔ 0<z :=
  mul_pos_iff_of_pos_left hs

end
end Observable
