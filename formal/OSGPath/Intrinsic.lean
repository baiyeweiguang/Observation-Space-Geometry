import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
namespace OSG.Intrinsic
variable {m n : Type} [Fintype n] [Fintype m]

/-- Orthogonal splitting of a second derivative. The tangential component
J c is exactly the contraction of the connection with the gradient. -/
theorem stress (J : Matrix m n ℝ) (s k normal : m → ℝ) (c : n → ℝ)
    (h : k = normal + J *ᵥ c) :
    s ⬝ᵥ k - (Jᵀ *ᵥ s) ⬝ᵥ c = s ⬝ᵥ normal := by
  rw [h,dotProduct_add, dotProduct_mulVec,mulVec_transpose,add_sub_cancel_right]

/-- The inhomogeneous part of a nonlinear coordinate change is killed
by a normal residual. -/
theorem chart_stress (J : Matrix m n ℝ) (s k : m → ℝ) (c : n → ℝ)
    (h : Jᵀ *ᵥ s = 0) : s ⬝ᵥ (k + J *ᵥ c) = s ⬝ᵥ k := by
  simpa [h] using stress J s (k + J *ᵥ c) k c rfl

omit [Fintype m] in
/-- Discrete algebra of an exact connection correction on a covector.
Both ordinary derivatives have the same extra chain rule term. -/
theorem covariant (T : Matrix n m ℝ) (g w r : n → ℝ)
    (p q extra : m → ℝ) (k : ℝ)
    (hp : p = Tᵀ *ᵥ w + extra) (hq : q = Tᵀ *ᵥ r + extra) :
    p - q + k • (Tᵀ *ᵥ g) = Tᵀ *ᵥ (w-r+k • g) := by
  rw [hp,hq,mulVec_add,mulVec_sub,mulVec_smul]
  abel

omit [Fintype n] in
/-- Conditional projection of observation columns is the Schur complement. -/
theorem projected_gram [DecidableEq m] (J : Matrix m n ℝ) (P : Matrix m m ℝ)
    (hs : Pᵀ = P) (hi : P * P = P) :
    ((1-P)*J)ᵀ * ((1-P)*J) = Jᵀ*J - Jᵀ*P*J := by
  have he : (1-P)ᵀ * (1-P) = 1 - P := by
    rw [transpose_sub, transpose_one, hs, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Jᵀ, he, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul]

omit [Fintype m] in
/-- Reduced normal equations for the true Hessian at a private stationary point. -/
theorem profile (A : Matrix n n ℝ) (L : Matrix n m ℝ) {p : Type} [Fintype p]
    (Y : Matrix n p ℝ) (R : Matrix p m ℝ) (hs : Aᵀ = A)
    (hr : Yᵀ * A * Y * R = Yᵀ * A * L) :
    (L-Y*R)ᵀ * A * (L-Y*R) =
      Lᵀ*A*L - Rᵀ*(Yᵀ*A*Y)*R := by
  have h := congrArg Matrix.transpose hr
  simp only [transpose_mul,transpose_transpose,hs,Matrix.mul_assoc] at h hr
  simp only [transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Yᵀ A (Y*R), Matrix.mul_assoc,hr]
  have e := congrArg (fun F => F * R) h
  simp only [Matrix.mul_assoc,hr] at e
  rw [← e]
  abel
end OSG.Intrinsic

