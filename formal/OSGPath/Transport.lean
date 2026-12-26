import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
noncomputable section
namespace OSG.Transport
open Matrix
variable {n k m : Type} [Fintype n] [Fintype k]

/-- R is the Ritz defect, X the harmonic response. P can be any
projector whose range contains X. The defect governs the missed modes. -/
theorem missed (P F : Matrix n n ℝ) (Z X R : Matrix n k ℝ) (A : Matrix k k ℝ)
    (hX : X = Z - F*Z) (hR : R = F*Z - Z*A) (hP : P*X=X) :
    (Z-P*Z) - (Z-P*Z)*A = R-P*R := by
  rw [hX, Matrix.mul_sub] at hP
  have eq : P*(F*Z) = P*Z - (Z-F*Z) := by rw [← hP]; abel
  rw [hR, Matrix.mul_sub, eq, ← Matrix.mul_assoc, Matrix.sub_mul]
  abel

omit [Fintype k] in
/-- The complementary query K can be assembled by removing the local
signal from the total signal. Here U is the local signal injection. -/
theorem exterior (G : Matrix n n ℝ) (Z U : Matrix n k ℝ) :
    (Z-U)ᵀ * G * (Z-U) =
    Zᵀ*G*Z - Uᵀ*G*Z - Zᵀ*G*U + Uᵀ*G*U := by
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

omit [Fintype k] in
theorem compressed_error (G : Matrix n n ℝ) (X Y : Matrix n k ℝ)
    (hg : Gᵀ=G) (orth : Yᵀ * (G*(X-Y)) = 0) :
    Xᵀ*G*X - Yᵀ*G*Y = (X-Y)ᵀ*G*(X-Y) := by
  have h := congrArg Matrix.transpose orth
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.transpose_zero, hg, Matrix.mul_sub, Matrix.mul_assoc, sub_eq_zero] at h orth
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [h,orth]; abel
end OSG.Transport
