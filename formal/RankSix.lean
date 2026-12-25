import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OSGShape
open Matrix
open scoped Matrix
noncomputable section

abbrev R3 := Fin 3
abbrev Six := Sum R3 R3
variable {n : Type} [Fintype n]

def stress (P U S : Matrix n R3 ℝ) :=
  S * Uᵀ + U * Sᵀ - U * (Pᵀ * S) * Uᵀ

-- A rank certificate by explicit factorization through a six-element index.
theorem rankSix (P U S : Matrix n R3 ℝ) :
    ∃ (A : Matrix n Six ℝ) (B : Matrix Six n ℝ), Fintype.card Six = 6 ∧
      stress P U S = A * B := by
  let T := S - U * (Pᵀ * S)
  let A : Matrix n Six ℝ := Matrix.of (fun i j => Sum.elim (T i) (U i) j)
  let B : Matrix Six n ℝ := Matrix.of (fun i j => Sum.elim (fun k => U j k) (fun k => S j k) i)
  refine ⟨A, B, by simp [Six, R3], ?_⟩
  have ht : stress P U S = T * Uᵀ + U * Sᵀ := by
    dsimp [stress,T]
    rw [Matrix.sub_mul]
    exact (sub_add_eq_add_sub _ _ _).symm
  rw [ht]
  ext i j
  simp [Matrix.mul_apply, A, B, Six, Fintype.sum_sum_type]

theorem action (P U S : Matrix n R3 ℝ)
    (hu : Uᵀ * P = 1) (hm : Sᵀ * P = Pᵀ * S) :
    stress P U S * P = S := by
  simp only [stress, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    hu, hm, Matrix.mul_one, add_sub_cancel_right]

theorem symmetric (P U S : Matrix n R3 ℝ)
    (hm : Sᵀ * P = Pᵀ * S) : (stress P U S)ᵀ = stress P U S := by
  simp only [stress, transpose_sub, transpose_add, transpose_mul, transpose_transpose, hm]
  rw [add_comm (U * Sᵀ)]
  simp only [Matrix.mul_assoc]

theorem centered (P U S : Matrix n R3 ℝ) (ones : Matrix n (Fin 1) ℝ)
    (hu : Uᵀ * ones = 0) (hs : Sᵀ * ones = 0) :
    stress P U S * ones = 0 := by
  simp [stress, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hu, hs]

-- Algebraic cross-product identity in three coordinates.
def triple (a b c : R3 → ℝ) : ℝ :=
    a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)

theorem polarizedMoment (s w y dw dy : R3 → ℝ) :
    triple s (w+dw) (y+dy) - triple s w y - triple s dw dy =
      triple dy s w + triple dw y s := by
  simp only [triple, Pi.add_apply]
  ring

theorem polarizedDepth (bx fx by' fy : ℝ) :
    (bx+by')*(fx+fy)-bx*fx-by'*fy = bx*fy+by'*fx := by ring

-- Compatibility quotient for cumulative apparent motion.
theorem midpoint (a b σ ω : ℝ) :
    ((a+b)/2)*(σ*ω) = a*(σ*ω/2) + b*(σ*ω/2) := by ring

-- A particular direction chosen by solving the model's correction equation.
theorem correctionGain (old trial m curvature : ℝ)
    (eqn : trial = old - 2*m + curvature)
    (h : curvature < 2*m) : trial < old := by linarith

end
end OSGShape

namespace OSGShape
open Matrix
open scoped Matrix
noncomputable section
variable {n : Type} [Fintype n]
-- For any symmetric representative, the rigid bilinear difference
-- on two compatible tangents depends on its action on P only.
theorem contraction (L : Matrix n n ℝ) (P S X : Matrix n R3 ℝ) (Ω : Matrix R3 R3 ℝ)
    (h : L * P = S) :
    Xᵀ * L * (P * Ω) = Xᵀ * S * Ω := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, h, Matrix.mul_assoc]

theorem representative (L F : Matrix n n ℝ) (P X : Matrix n R3 ℝ) (Ω : Matrix R3 R3 ℝ)
    (h : L * P = F * P) :
    Xᵀ * L * (P * Ω) = Xᵀ * F * (P * Ω) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, h, Matrix.mul_assoc Xᵀ F, Matrix.mul_assoc F]

-- Truncation of a local inverse affects only exterior coupling.
theorem localError (B H C : Matrix R3 R3 ℝ) (x y : Matrix R3 (Fin 1) ℝ)
    (bh : B * H = 1) :
    B * (H * x + C * y) - x = B * C * y := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, bh, Matrix.one_mul, add_sub_cancel_left, Matrix.mul_assoc]

end
end OSGShape

namespace OSGShape
open Matrix
open scoped Matrix
noncomputable section

-- Three consecutive equal-depth views with a common horizontal point shift.
theorem tripleTrack (p a b : ℝ) :
    p^2 + (p+a)^2 + (p+a+b)^2 =
      3*(p + (2*a+b)/3)^2 + (2*a^2+2*a*b+2*b^2)/3 := by ring

-- A tridiagonal positive system cannot annihilate the last response
-- to a nonzero impulse at the first node. Induct backwards from the end.
theorem noLocalInverse (N : ℕ) (x diag : ℕ → ℝ)
    (first : diag 0*x 0 + x 1 = 1)
    (boundary : x (N+1) = 0)
    (recurrence : ∀ i < N, x i + diag (i+1)*x (i+1) + x (i+2) = 0) :
    x N ≠ 0 := by
  intro h
  have aux : ∀ n : ℕ, (∀ i < n, x i + diag (i+1)*x (i+1) + x (i+2) = 0) →
      x (n+1) = 0 → x n = 0 → False := by
    intro n
    induction n with
    | zero =>
      intro _ hx hy
      rw [hy, hx] at first
      norm_num at first
    | succ n ih =>
      intro rec' hx hy
      have a := rec' n (Nat.lt_succ_self n)
      rw [hy, hx] at a
      apply ih (fun i hi => rec' i (Nat.lt_succ_of_lt hi)) hy
      simpa using a
  exact aux N recurrence boundary h

-- Restricted additive Schwarz, no dimension assumptions on the exterior.
theorem exterior {m k j : Type} [Fintype m] [Fintype k] [DecidableEq m]
    (B H : Matrix m m ℝ) (C : Matrix m k ℝ)
    (x : Matrix m j ℝ) (y : Matrix k j ℝ) (bh : B * H = 1) :
    B * (H * x + C * y) - x = B * C * y := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, bh, Matrix.one_mul, add_sub_cancel_left, Matrix.mul_assoc]

-- For exact tangent solves the residual between the Newton and shape systems
-- contains one extra application of curvature.
theorem secondOrderResidual {m j : Type} [Fintype m]
    (H B : Matrix m m ℝ) (d c g a : Matrix m j ℝ)
    (first : H * d = -g) (corr : H * c = -(a + B * d)) :
    (H+B) * (d+c) + g + a = B*c := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, first, corr]
  ext i k
  simp only [Matrix.add_apply, Matrix.neg_apply]
  ring
end
end OSGShape

namespace OSGShape
noncomputable section
-- Contract the axial part before evaluating the curvature.
theorem axialCancellation (a b xp xm ry rx u : ℝ)
    (motion : xp - xm = rx + u) :
    ry + b*xp - a*xm =
      (ry + ((a+b)/2)*rx) + ((a+b)/2)*u + (b-a)*((xp+xm)/2) := by
  rw [show u = xp - xm - rx by linarith]
  ring

-- A radial displacement at first order cancels the rotational term.
theorem pureAxial (k spin : ℝ) : k*spin + (-k)*spin = 0 := by ring

-- Residual at the predicted point plus normal shape term approximates
-- the full gradient to the sum of the two remainder estimates.
theorem gradientError (full frozen shape missing tilt r s : ℝ)
    (identity : full = frozen + shape + missing + tilt)
    (m : -r ≤ missing ∧ missing ≤ r) (t : -s ≤ tilt ∧ tilt ≤ s) :
    -(r+s) ≤ full - (frozen + shape) ∧ full - (frozen + shape) ≤ r+s := by
  constructor <;> linarith

end
end OSGShape
