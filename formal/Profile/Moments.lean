import Profile.Core
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace Profile
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def moment (w : I → ℝ) (φ : I → J → ℝ) (j : J) : ℝ := ∑ i, w i * φ i j

theorem moment_contract (w : I → ℝ) (φ : I → J → ℝ) (c : J → ℝ) :
    ∑ j, c j * moment w φ j = ∑ i, w i * ∑ j, c j * φ i j := by
  simp only [moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Fintype J] in
theorem moment_join (w u : I → ℝ) (φ : I → J → ℝ) (j : J) (a b : ℝ) :
    moment (fun i => a*w i + b*u i) φ j =
      a*moment w φ j+b*moment u φ j := by
  simp only [moment,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem certified_moment (w f : I → ℝ) (φ : I → J → ℝ) (c : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (ρ B : ℝ) (D : ℕ)
    (h : ∀ i, |f i - ∑ j, c j * φ i j| ≤ B*ρ^(D+1)) :
    |(∑ i, w i*f i) - ∑ j, c j*moment w φ j| ≤ B*ρ^(D+1) := by
  rw [moment_contract]
  exact sum_envelope w f _ _ hw hm h

def sizeBound (m b D : ℕ) :=
  ∑ j ∈ range (D/b+1), (m+j-1).choose j * (D-b*j+3).choose 3

theorem counts_at_eight :
    sizeBound 3 3 8 = 393 ∧ sizeBound 5 3 8 = 595 ∧
    sizeBound 7 3 8 = 837 ∧ sizeBound 9 3 8 = 1119 ∧
    sizeBound 11 3 8 = 1441 ∧ sizeBound 13 3 8 = 1803 ∧
    Nat.choose 11 3 = 165 := by
  decide +kernel

end Profile
