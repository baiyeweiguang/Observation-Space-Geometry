import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace OSG.Innovation
open Matrix
variable {n p r m : Type} [Fintype n] [Fintype p] [Fintype r] [Fintype m]
    [DecidableEq n] [DecidableEq p]

omit [Fintype p] in
/-- A normalized projection erases the overlap Gram of the observed core. -/
theorem innovation_gram (A : Matrix m p ℝ) (U : Matrix m r ℝ)
    [DecidableEq r] (ha : Aᵀ*A = 1) (hu : Uᵀ*U = 1) :
    (A - U*(Uᵀ*A))ᵀ * (A-U*(Uᵀ*A)) = 1 - (Uᵀ*A)ᵀ*(Uᵀ*A) := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ha, Matrix.transpose_mul U, Matrix.transpose_mul Uᵀ,
      Matrix.transpose_transpose]
  have h : Uᵀ * (U * (Uᵀ*A)) = Uᵀ*A := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  simp only [Matrix.mul_assoc,h,sub_self,sub_zero]

/-- Exact multiplicative volume law when conditioning the last block of any prefix.
X contains arbitrary history coefficients, W whitens the innovation. -/
theorem volume_step (A : Matrix m (n ⊕ p) ℝ) (X : Matrix n p ℝ)
    (W D : Matrix p p ℝ) (hw : Wᵀ * D * W = 1) :
    let B := A * Matrix.fromBlocks (1 : Matrix n n ℝ) X 0 W
    (Bᵀ * B).det * D.det = (Aᵀ*A).det := by
  dsimp only
  have h := congrArg Matrix.det hw
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  calc
    _ = (W.det * D.det * W.det) * (Aᵀ * A).det := by ring
    _ = _ := by rw [h, one_mul]

/-- The exact local gain can be subtracted in any elimination schedule
that provides positive Gram determinants and this volume law. -/
theorem log_step (a b d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : b*d=a) :
    -Real.log b = -Real.log a - (-Real.log d) := by
  rw [← h, Real.log_mul hb.ne' hd.ne']
  ring

/-- Exchange step for a total rank budget. -/
theorem rank_exchange (cost x y : ℝ) (h : x ≤ y) :
    cost-y ≤ cost-x := sub_le_sub_left h cost

/-- Nonnegative distortion per eigenvalue. -/
theorem eigen_charge (t : ℝ) (ht : 0 < t) :
    0 ≤ t - 1 - Real.log t := sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht)

/-- Lower bound from the two spectral endpoints, expressed in log units. -/
theorem endpoints (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*Real.log ((a+b)/2) - Real.log a - Real.log b ≤
    (a - 1 - Real.log a) + (b - 1 - Real.log b) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (a+b)/2 from
    div_pos (add_pos ha hb) (by norm_num))
  linarith

end OSG.Innovation
