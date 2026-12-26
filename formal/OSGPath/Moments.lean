import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
noncomputable section
namespace OSG.Moments
open Matrix
variable {n r p : Type} [Fintype n] [Fintype r]

/-- The second and third moments of a whole batch are determined by thin data. -/
theorem moments23 [DecidableEq r] (E : Matrix n n ℝ) (Z : Matrix n p ℝ)
    (U : Matrix n r ℝ) (B : Matrix r p ℝ) (hs : Eᵀ=E) (hu : Uᵀ*U=1) (h : E*Z=U*B) :
    Zᵀ * E * E * Z = Bᵀ * B ∧
    Zᵀ * E * E * E * Z = Bᵀ * (Uᵀ*E*U) * B := by
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hs] at ht
  constructor
  · rw [ht, Matrix.mul_assoc _ E Z, h, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
        hu, Matrix.one_mul]
  · rw [ht, Matrix.mul_assoc _ E Z, h]
    simp only [Matrix.mul_assoc]

omit [Fintype r] in
/-- Resolvent identity at unit parameter, given AX=Z and AW=Z-AZ. -/
theorem response (A : Matrix n n ℝ) (Z X W : Matrix n p ℝ)
    (ha : Aᵀ=A) (hx : X=Z+W) (hw : A*W=Z-A*Z) :
    Zᵀ*X = Zᵀ*Z+Zᵀ*(Z-A*Z)+(Z-A*Z)ᵀ*W := by
  have h : (A*Z)ᵀ*W=Zᵀ*(Z-A*Z) := by
    rw [Matrix.transpose_mul, ha, Matrix.mul_assoc,hw]
  rw [hx, Matrix.mul_add, Matrix.transpose_sub, Matrix.sub_mul, h]
  abel

omit [Fintype r] in
/-- Orthogonality certifies the recursive energy defect for this query. -/
theorem remainder (A : Matrix n n ℝ) (Y W V : Matrix n p ℝ)
    (ha : Aᵀ=A) (hw : A*W=Y) (ho : Vᵀ*(Y-A*V)=0) :
    Yᵀ*W-Yᵀ*V=(W-V)ᵀ*A*(W-V) := by
  rw [← Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul,
    ← hw, Matrix.transpose_mul, ha, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_sub A W, hw, ho, sub_zero]

end OSG.Moments
