import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace OSG.Relative
open Matrix
variable {n k : Type} [Fintype n] [Fintype k]

/-- A change supported on one port only sees the compressed block.
Other interfaces need not be statistically independent. -/
theorem restriction (Q : Matrix n k ℝ) (F : Matrix n n ℝ) (X Y : Matrix k k ℝ) :
    trace ((Q*(X-Y)*Qᵀ)*F) = trace ((X-Y)*(Qᵀ*F*Q)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

/-- The paired correction has zero trace contribution if it inverts
a compression whose diagonal entries sum to its dimension. -/
theorem centered [DecidableEq k] (Q : Matrix n k ℝ) (F : Matrix n n ℝ)
    (X : Matrix k k ℝ) (h : X*(Qᵀ*F*Q) = 1)
    (ht : trace (Qᵀ*F*Q) = trace (1 : Matrix k k ℝ)) :
    trace ((Q*(X-1)*Qᵀ)*F) = 0 := by
  rw [restriction, Matrix.sub_mul, h, Matrix.one_mul, Matrix.trace_sub, ht, sub_self]

/-- Precompute U instead of transporting the interface correction twice. -/
theorem lifted [DecidableEq n] [DecidableEq k] (R : Matrix n n ℝ)
    (Q : Matrix n k ℝ) (X : Matrix k k ℝ) :
    R*(1-Q*Qᵀ+Q*X*Qᵀ)*Rᵀ = R*Rᵀ + (R*Q)*(X-1)*(R*Q)ᵀ := by
  simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel
end OSG.Relative
