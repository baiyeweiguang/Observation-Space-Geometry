import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
noncomputable section
namespace OSG.LocalResponse
open Matrix
variable {n p k : Type}

/-- A local response with sparse support is Galerkin. The unclaimed
matrix of squared canonical correlations is exactly the dual residual Gram.
Z is the exact response, X the sparse one, R its residual, U the dual solve. -/
theorem exact_miss [Fintype n] (G : Matrix n n ℝ) (B X Z R U : Matrix n p ℝ)
    (hg : Gᵀ=G) (hz : G*Z=B) (hr : B-G*X=R)
    (hu : U=Z-X) (ho : Xᵀ*R=0) :
    Bᵀ*Z - Bᵀ*X = Rᵀ*U := by
  have h : (G*X)ᵀ * U = 0 := by
    rw [Matrix.transpose_mul, hg, Matrix.mul_assoc, hu, Matrix.mul_sub,
        hz, hr, ho]
  rw [← Matrix.mul_sub, ← hu, ← hr, Matrix.transpose_sub, Matrix.sub_mul,
      h, sub_zero]

/-- An extension by a disjoint subspace orthogonalized against the old patch.
M is the residualized test matrix and A solves its small normal equations. -/
theorem extension [Fintype n] [Fintype k] (G : Matrix n n ℝ)
    (X B : Matrix n p ℝ) (M : Matrix n k ℝ) (A : Matrix k p ℝ)
    (h : Mᵀ*(B-G*X) = (Mᵀ*G*M)*A) (ho : Mᵀ*(G*X)=0) :
    Bᵀ*(X+M*A)-Bᵀ*X = Aᵀ*(Mᵀ*G*M)ᵀ*A := by
  rw [Matrix.mul_sub, ho, sub_zero] at h
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul] at ht
  rw [Matrix.mul_add, add_sub_cancel_left, ← Matrix.mul_assoc, ht]

/-- Any SPD lower bound D gives a computable dual upper bound by completing
the square. Uses a pair of test matrices, with no inverse in the statement. -/
theorem dual_square [Fintype n] (G D : Matrix n n ℝ) (R U V : Matrix n p ℝ)
    (hd : Dᵀ=D) (hg : Gᵀ=G) (hu : G*U=R) (hv : D*V=R) :
    Rᵀ*V - Rᵀ*U =
    (V-U)ᵀ*D*(V-U) + Uᵀ*(G-D)*U := by
  have hv' : Vᵀ*D=Rᵀ := by rw [← hv, Matrix.transpose_mul,hd]
  have hu' : Uᵀ*G=Rᵀ := by rw [← hu, Matrix.transpose_mul,hg]
  have h : Uᵀ*D*V=Rᵀ*U := by
    rw [Matrix.mul_assoc, hv, ← hu', Matrix.mul_assoc, hu]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
    hv', hu', h]
  abel

/-- The transport equation at a stationary point includes the stress Hessian. -/
theorem flow_error [Fintype n] (H : Matrix n n ℝ) (v w b : Matrix n p ℝ)
    (hv : H*v=b) :
    (w-v)ᵀ * (H*w-b) = (w-v)ᵀ * H * (w-v) := by
  rw [Matrix.mul_assoc, Matrix.mul_sub H w, hv]
end OSG.LocalResponse
