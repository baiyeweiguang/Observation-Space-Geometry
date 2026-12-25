import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
/-! Normalized maximal minors on the bases of a column matrix.
Connectivity is an explicit hypothesis on the single-exchange graph. -/
noncomputable section
namespace ObsGeom
open Finset
variable {E B : Type*} [DecidableEq E]

def swapBasis (S : B → Finset E) (i j : B) (e f : E) : Prop :=
  e ∈ S i ∧ f ∈ S j ∧ (S i).erase e = (S j).erase f

def adjacentBasis (S : B → Finset E) (i j : B) : Prop :=
  ∃ e f, swapBasis S i j e f

def monBasis (S : B → Finset E) (z : E → ℝ) (i : B) := ∏ e ∈ S i, z e

omit [DecidableEq E] in
theorem mon_nonzero (S : B → Finset E) {z : E → ℝ} (nz : ∀ e, z e ≠ 0) (i : B) :
    monBasis S z i ≠ 0 := prod_ne_zero_iff.mpr (fun e _ => nz e)

theorem mon_swap {S : B → Finset E} {i j : B} {e f : E}
    (h : swapBasis S i j e f) (z : E → ℝ) :
    monBasis S z j * z e = monBasis S z i * z f := by
  unfold monBasis
  rw [← prod_erase_mul _ _ h.1,← prod_erase_mul _ _ h.2.1,h.2.2,
    mul_assoc,mul_assoc,mul_comm (z f)]

theorem exchange_chart (S : B → Finset E) (r : B)
    (conn : ∀ i, Relation.EqvGen (adjacentBasis S) r i) (z : E → ℝ)
    (nz : ∀ e, z e ≠ 0) (p : B → ℝ) :
    (p r = 1 ∧ ∀ i j e f, swapBasis S i j e f → p j*z e = p i*z f) ↔
      ∀ i, p i = monBasis S z i / monBasis S z r := by
  have hm := mon_nonzero S nz
  constructor
  · rintro ⟨hr,he⟩
    have step (i j) (h : adjacentBasis S i j) :
        p i / monBasis S z i = p j / monBasis S z j := by
      obtain ⟨e,f,hs⟩ := h
      apply (div_eq_div_iff (hm i) (hm j)).mpr
      apply mul_right_cancel₀ (nz e)
      rw [mul_assoc,mon_swap hs z,← mul_assoc,mul_right_comm,← he i j e f hs,mul_right_comm]
    have same (i j) (c : Relation.EqvGen (adjacentBasis S) i j) :
        p i / monBasis S z i = p j / monBasis S z j := by
      induction c with
      | rel _ _ h => exact step _ _ h
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ a b => exact a.trans b
    intro i
    have hd := (div_eq_div_iff (hm r) (hm i)).mp (same _ _ (conn i))
    rw [hr,one_mul] at hd
    exact (eq_div_iff (hm r)).mpr hd.symm
  · intro he
    refine ⟨(he r).trans (div_self (hm r)),fun i j e f h => ?_⟩
    rw [he i,he j,div_mul_eq_mul_div,div_mul_eq_mul_div,mon_swap h z]
end ObsGeom
