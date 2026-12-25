import Coupled.Gram

/-! A generic moment argument for independence, and the exact Gram
feature count. Input moment identities are verified separately. -/
noncomputable section
namespace Coupled
open Finset

theorem moments_extract {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (v : J → I → ℝ) (a : J → ℝ) (d : J → ℝ)
    (h : ∀ i j, (∑ x, v i x * v j x) = if i=j then d i else 0) (j : J) :
    (∑ x, (∑ i, a i * v i x) * v j x) = a j * d j := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have he (i : J) :
      (∑ x, a i * v i x * v j x) = a i * (if i=j then d i else 0) := by
    rw [← h]
    simp_rw [mul_assoc, ← mul_sum]
  simp_rw [he]
  simp

theorem moments_independent {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (v : J → I → ℝ) (a : J → ℝ) (d : J → ℝ)
    (h : ∀ i j, (∑ x, v i x * v j x) = if i=j then d i else 0)
    (hp : ∀ i, 0 < d i) (he : ∀ x, (∑ i, a i * v i x) = 0) :
    ∀ j, a j = 0 := by
  intro j
  have h0 := moments_extract v a d h j
  simp_rw [he,zero_mul,sum_const_zero] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_right (hp j).ne'

def dimension (k r : ℝ) := 1+3*r+9*k+r*(r+1)/2+3*k*r+9*k*(k-1)/2

theorem camera_count (k : ℝ) : dimension k k = 1+8*k*(k+1) := by
  unfold dimension
  ring

theorem reference_count (k : ℝ) : dimension (k-1) (k-1) = 1+8*k*(k-1) := by
  rw [camera_count]
  ring

end Coupled
