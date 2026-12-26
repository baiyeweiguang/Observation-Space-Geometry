import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace OSG.Energy
open Matrix
variable {n p : Type} [Fintype n]

/-- Operator-valued version of the label-free loss. -/
theorem gap (G : Matrix n n ℝ) (B Y X : Matrix n p ℝ)
    (hs : Gᵀ=G) (hx : G*X=B) :
    Bᵀ*X - (Bᵀ*Y + Yᵀ*B - Yᵀ*G*Y) = (X-Y)ᵀ*G*(X-Y) := by
  subst B
  simp only [Matrix.transpose_mul, hs, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Re-fitting coefficients inside a predicted span improves the Gram loss. -/
theorem reprojection (G : Matrix n n ℝ) (B V Y : Matrix n p ℝ)
    (hs : Gᵀ=G) (ho : (V-Y)ᵀ*(B-G*V)=0) :
    (Bᵀ*V + Vᵀ*B - Vᵀ*G*V) - (Bᵀ*Y + Yᵀ*B - Yᵀ*G*Y)
     = (V-Y)ᵀ * G * (V-Y) := by
  have ht := congrArg Matrix.transpose ho
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
     Matrix.transpose_zero, hs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at ht ho ⊢
  calc
    _ = Vᵀ * (G * V) - Vᵀ * (G * Y) - (Yᵀ * (G * V) - Yᵀ * (G * Y)) +
        (Vᵀ * B - Yᵀ * B - (Vᵀ * (G * V) - Yᵀ * (G * V))) +
        (Bᵀ * V - Bᵀ * Y - (Vᵀ * (G * V) - Vᵀ * (G * Y))) := by abel
    _ = _ := by rw [ho, ht]; abel

/-- Convert a scalar eigenvalue loss to a log price loss. -/
theorem price_gap (x y : ℝ) (hx : x < 1) (hy : y < 1) :
    -Real.log (1-x) - (-Real.log (1-y)) ≤ (x-y)/(1-x) := by
  have hp := sub_pos.mpr hx
  have hq := sub_pos.mpr hy
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne', div_sub_one hp.ne'] at h
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have he : 1 - y - (1 - x) = x - y := by ring
  rw [he] at h
  exact h

end OSG.Energy
