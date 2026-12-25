import Coupled.Gram

/-! Positivity and error propagation for polynomial replacement. Matrix
composition below applies to any linear representation of a pose. -/
noncomputable section
namespace Coupled
open Finset

def block (M f r : ℝ) := (1-r)^2*f+2*M*r

theorem filter_factor {x z P r : ℝ} (hz : z ≠ 0) (hp : z*P = 1-r) :
    x^2*P^2 = (1-r)^2*(x/z)^2 := by
  rw [← hp]
  field_simp

theorem filter_floor {M f r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hf : 0 ≤ f) :
    min M f ≤ block M f r := by
  unfold block
  rcases le_total M f with h|h
  · rw [min_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (1-r)),
      mul_nonneg hm (sq_nonneg r)]
  rw [min_eq_right h]
  linarith only [mul_le_mul_of_nonneg_right h hr, mul_nonneg hf (sq_nonneg r)]

theorem filter_ceiling {M f r : ℝ} (hf : 0 ≤ f) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    block M f r ≤ f+2*M*r := by
  unfold block
  have h : (1-r)^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h hf]

theorem filter_invalid {M r v : ℝ} (hm : 0 ≤ M) (hr : 1 ≤ r) (hv : 0 ≤ v) :
    M ≤ v+2*M*r := by
  linarith [mul_le_mul_of_nonneg_left hr hm]

theorem safe_cell {z z' η Z h : ℝ} (hz : η ≤ z)
    (he : |z'-z| ≤ 3*Z*h) (hh : 6*Z*h ≤ η) : η/2 ≤ z' := by
  linarith [(abs_le.mp he).1]

theorem filter_error {v raw m eps M r k : ℝ}
    (h0 : v ≤ raw+2*k*M*r) (h1 : raw ≤ m+eps/2)
    (h2 : 4*k*M*r ≤ eps) : v ≤ m+eps := by linarith

theorem merge_errors {f g a b e d : ℝ} (hf : f ≤ a) (hu : a ≤ f+e)
    (hg : g ≤ b) (hv : b ≤ g+d) :
    f+g ≤ a+b ∧ a+b ≤ (f+g)+(e+d) := by constructor <;> linarith

theorem hide_error {I : Type*} (f g : I → ℝ) (u v e : ℝ)
    (h : ∀ i, f i ≤ g i ∧ g i ≤ f i+e)
    (hu : ∀ i, u ≤ f i) (hv : ∀ i, v ≤ g i)
    (au : ∀ r, u < r → ∃ i, f i < r) (av : ∀ r, v < r → ∃ i, g i < r) :
    u ≤ v ∧ v ≤ u+e := by
  constructor
  · by_contra! h0
    obtain ⟨i,hi⟩ := av u h0
    exact (not_lt_of_ge ((hu i).trans (h i).1)) hi
  by_contra! h0
  obtain ⟨i,hi⟩ := au (v-e) (by linarith)
  linarith [(h i).2,hv i]

def pairing {I : Type*} [Fintype I] (A B : I → I → ℝ) :=
  ∑ i, ∑ j, A i j*B i j

theorem hide_right {I : Type*} [Fintype I] (W A B : I → I → ℝ) :
    pairing W (mult A B) = pairing (mult W (trn B)) A := by
  unfold pairing mult trn
  apply sum_congr rfl
  intro i _
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem hide_left {I : Type*} [Fintype I] (W A B : I → I → ℝ) :
    pairing W (mult A B) = pairing (mult (trn A) W) B := by
  unfold pairing mult trn
  simp_rw [mul_sum,sum_mul]
  conv => lhs; arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Coupled
