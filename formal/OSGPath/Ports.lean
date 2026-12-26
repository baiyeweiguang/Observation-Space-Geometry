import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace OSG.Ports
open Matrix
variable {n k m : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Leave the orthogonal detail unchanged and act by W on the thin interface. -/
def lift (U : Matrix n k ℝ) (W : Matrix k k ℝ) : Matrix n n ℝ :=
  1 - U*Uᵀ + U*W*Uᵀ

theorem on_port (U : Matrix n k ℝ) (W : Matrix k k ℝ) (h : Uᵀ*U=1) :
    lift U W * U = U*W := by
  simp only [lift, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_one, sub_self, zero_add]

omit [DecidableEq k] in
theorem on_detail (U : Matrix n k ℝ) (W : Matrix k k ℝ) (X : Matrix n m ℝ)
    (h : Uᵀ*X=0) : lift U W * X=X := by
  simp only [lift, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_zero, sub_zero, add_zero]

theorem composition (U : Matrix n k ℝ) (W V : Matrix k k ℝ) (h : Uᵀ*U=1) :
    lift U W * lift U V = lift U (W*V) := by
  rw [show lift U V = 1 - U*Uᵀ + U*V*Uᵀ from rfl, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc _ U, on_port U W h, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc _ U, on_port U W h]
  simp only [lift, Matrix.mul_assoc]
  abel

theorem symmetric_application (U : Matrix n k ℝ) (W : Matrix k k ℝ) (h : Uᵀ*U=1) :
    lift U W * (lift U W)ᵀ = lift U (W*Wᵀ) := by
  have ht : (lift U W)ᵀ = lift U Wᵀ := by
    simp only [lift, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_assoc]
  rw [ht, composition U W Wᵀ h]

omit [DecidableEq n] [DecidableEq k] [Fintype k] in
/-- Exact gain matrix from conditioning a whole port on a selected neighborhood.
X is the old Galerkin solution, Y the improved one. -/
theorem nested (G : Matrix n n ℝ) (B X Y : Matrix n k ℝ)
    (hs : Gᵀ=G) (hx : Xᵀ*(B-G*X)=0)
    (hy : Yᵀ*(B-G*Y)=0) (hxy : Xᵀ*(B-G*Y)=0) :
    Bᵀ*Y-Bᵀ*X=(Y-X)ᵀ*G*(Y-X) := by
  have h₁ := congrArg Matrix.transpose hx
  have h₂ := congrArg Matrix.transpose hy
  have h₃ := congrArg Matrix.transpose hxy
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
    Matrix.transpose_zero, Matrix.mul_sub, hs, Matrix.mul_assoc,
    sub_eq_zero] at h₁ h₂ h₃ hx hxy
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [h₁, h₂, ← h₃, ← hxy, hx, h₁]; abel

theorem telescope (d l r q : ℝ) (hl : 0 < l) (hr : 0 < r) (hq : 0 < q) (h : d=l*r*q) :
    -Real.log d = -Real.log l - Real.log r - Real.log q := by
  rw [h, Real.log_mul (mul_pos hl hr).ne' hq.ne', Real.log_mul hl.ne' hr.ne']
  ring
end OSG.Ports

noncomputable section
namespace OSG.Ports
open Matrix
variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

theorem det_lift (U : Matrix n k ℝ) (W : Matrix k k ℝ) (h : Uᵀ*U=1) :
    (lift U W).det = W.det := by
  have he : lift U W = 1 + U*((W-1)*Uᵀ) := by
    rw [lift, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  rw [he, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]
  congr 1
  abel

theorem det_step (U : Matrix n k ℝ) (W : Matrix k k ℝ)
    (B G : Matrix n n ℝ) (h : Uᵀ*U=1) :
    let A := B * lift U W
    (Aᵀ * G * A).det = G.det * B.det^2 * W.det^2 := by
  dsimp only
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, det_lift U W h]
  ring

end OSG.Ports
