import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Direct proof for finite real camera and point blocks. The determinant checks
are the only linear solver preconditions. No inverse or optimality oracle is an input. -/
namespace OSGProof
noncomputable section
open Matrix
abbrev State (C P : Type) := (C → ℝ) × (P → ℝ)
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O]
def pair (u v : State C P) : ℝ := (u.1 ⬝ᵥ v.1) + (u.2 ⬝ᵥ v.2)
def energy (v : O → ℝ) := v ⬝ᵥ v

theorem energy_nonneg (v : O → ℝ) : 0 ≤ energy v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem square_expand (u v : O → ℝ) :
    energy (u+v) = energy u + 2*(u ⬝ᵥ v) + energy v := by
  unfold energy
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  ring

structure Design (C P O : Type) where
  a : Matrix O C ℝ
  b : Matrix O P ℝ

namespace Design
variable (J : Design C P O)
def push (x : State C P) := J.a *ᵥ x.1 + J.b *ᵥ x.2
def pull (r : O → ℝ) : State C P := (J.aᵀ *ᵥ r, J.bᵀ *ᵥ r)
theorem duality (u : O → ℝ) (v : State C P) :
    u ⬝ᵥ J.push v = pair (J.pull u) v := by
  simp only [push,pair,pull,dotProduct_add,dotProduct_mulVec,mulVec_transpose]

omit [Fintype O] in
theorem push_sub (x y : State C P) : J.push (x-y) = J.push x-J.push y := by
  simp only [push, Prod.fst_sub,Prod.snd_sub,mulVec_sub]
  abel

def D := J.bᵀ * J.b
def A := J.aᵀ * J.a
def B := J.aᵀ * J.b
def R := J.bᵀ * J.a
variable [DecidableEq P] [DecidableEq C]
def S := J.A - J.B * J.D⁻¹ * J.R
def regular : Prop := IsUnit J.D.det ∧ IsUnit J.S.det

def solve (y : State C P) : State C P :=
  let u := J.S⁻¹ *ᵥ (y.1 - J.B *ᵥ J.D⁻¹ *ᵥ y.2)
  (u, J.D⁻¹ *ᵥ (y.2 - J.R *ᵥ u))

theorem inv_apply {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (h : IsUnit M.det) (v : I → ℝ) : M *ᵥ M⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

theorem blocks (h : J.regular) (y : State C P) :
    J.A *ᵥ (J.solve y).1 + J.B *ᵥ (J.solve y).2 = y.1 ∧
    J.R *ᵥ (J.solve y).1 + J.D *ᵥ (J.solve y).2 = y.2 := by
  let u := (J.solve y).1
  have hc : J.S *ᵥ u = y.1 - J.B *ᵥ J.D⁻¹ *ᵥ y.2 := inv_apply J.S h.2 _
  have hp : (J.solve y).2 = J.D⁻¹ *ᵥ (y.2 - J.R *ᵥ u) := rfl
  rw [S, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hc
  rw [hp]
  constructor
  · rw [mulVec_sub,mulVec_sub]
    change J.A *ᵥ u + _ = _
    rw [sub_eq_iff_eq_add.mp hc]
    abel
  · rw [inv_apply _ h.1]
    change J.R *ᵥ u + _ = _
    abel

theorem normal (h : J.regular) (y : State C P) :
    J.pull (J.push (J.solve y)) = y := by
  have hx := J.blocks h y
  simp only [pull,push,mulVec_add,mulVec_mulVec]
  exact Prod.ext hx.1 hx.2

def gn (r : O → ℝ) := J.solve (-(J.pull r))

theorem orthogonal (h : J.regular) (r : O → ℝ) (v : State C P) :
    (r + J.push (J.gn r)) ⬝ᵥ J.push v = 0 := by
  rw [add_dotProduct,J.duality,J.duality,gn,J.normal h]
  simp only [pair, Prod.fst_neg,Prod.snd_neg,neg_dotProduct]
  ring

theorem model_identity (h : J.regular) (r : O → ℝ) (x : State C P) :
    energy (r+J.push x) = energy (r+J.push (J.gn r)) + energy (J.push (x-J.gn r)) := by
  have he := square_expand (r+J.push (J.gn r)) (J.push (x-J.gn r))
  rw [J.orthogonal h, mul_zero, add_zero] at he
  rw [show r+J.push (J.gn r)+J.push (x-J.gn r) = r+J.push x by rw [push_sub]; abel] at he
  exact he

theorem optimal (h : J.regular) (r : O → ℝ) (x : State C P) :
    energy (r+J.push (J.gn r)) ≤ energy (r+J.push x) := by
  rw [J.model_identity h r x]
  exact le_add_of_nonneg_right (energy_nonneg _)

def points (r : O → ℝ) := J.D⁻¹ *ᵥ (-(J.bᵀ *ᵥ r))

omit [Fintype C] [DecidableEq C] in
theorem point_optimal (h : IsUnit J.D.det) (r : O → ℝ) (v : P → ℝ) :
    energy (r+J.b *ᵥ J.points r) ≤ energy (r+J.b *ᵥ v) := by
  have hn : J.bᵀ *ᵥ (r+J.b *ᵥ J.points r) = 0 := by
    rw [mulVec_add,mulVec_mulVec]
    change _ + J.D *ᵥ J.D⁻¹ *ᵥ _ = 0
    rw [inv_apply _ h, add_neg_cancel]
  have ho : (r+J.b *ᵥ J.points r) ⬝ᵥ (J.b *ᵥ (v-J.points r)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose,hn,zero_dotProduct]
  have he := square_expand (r+J.b *ᵥ J.points r) (J.b *ᵥ (v-J.points r))
  rw [ho,mul_zero,add_zero] at he
  rw [show r+J.b *ᵥ J.points r + J.b *ᵥ (v-J.points r) = r+J.b *ᵥ v by rw [mulVec_sub]; abel] at he
  rw [he]
  exact le_add_of_nonneg_right (energy_nonneg _)
end Design
end
end OSGProof
