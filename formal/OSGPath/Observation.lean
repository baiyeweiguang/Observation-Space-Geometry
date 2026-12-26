import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section
namespace OSG.Observation
open Matrix
variable {m n p q k s : Type}

/-- After a first-order horizontal lift, the unknown second-order
vertical correction cannot be seen by the mixed cubic message. -/
theorem cubic_drop [Fintype m] [Fintype n] [Fintype q] (R : Matrix m n ℝ) (B : Matrix m q ℝ) (L : Matrix n p ℝ)
    (K : Matrix m s ℝ) (W : Matrix q s ℝ) (orth : (R*L)ᵀ * B = 0) :
    (R*L)ᵀ * (K + B*W) = Lᵀ * (Rᵀ * K) := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, orth, Matrix.zero_mul,
      add_zero, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Both normal equations hold after composing local and coarse lifts.
T is the forcing covector for any batch of directions, including either
the metric acceleration or the three-term symmetric response. -/
theorem lift_compose [Fintype n] [Fintype p] (H : Matrix n n ℝ) (U : Matrix n q ℝ) (L : Matrix n p ℝ)
    (V : Matrix p k ℝ) (T W : Matrix n s ℝ) (A : Matrix p s ℝ)
    (h₁ : Uᵀ * (H * L) = 0) (h₂ : Lᵀ * (H * W) = 0)
    (hf : Uᵀ * (H * W + T) = 0)
    (hc : Vᵀ * (Lᵀ * H * L * A + Lᵀ * T) = 0) :
    Uᵀ * (H * (W + L*A) + T) = 0 ∧
    (L*V)ᵀ * (H * (W + L*A) + T) = 0 := by
  rw [Matrix.mul_add H W, add_right_comm (H * W), ← Matrix.mul_assoc H L]
  constructor
  · rw [Matrix.mul_add, hf, ← Matrix.mul_assoc, h₁, Matrix.zero_mul, zero_add]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc Vᵀ, Matrix.mul_add Lᵀ, Matrix.mul_add Lᵀ,
      h₂, zero_add, add_comm (Lᵀ * T), ← Matrix.mul_assoc Lᵀ, ← Matrix.mul_assoc Lᵀ, hc]

/-- Symmetrizing the last two derivatives and pulling back commute. -/
def tri {X : Type} (C : X → X → X → ℝ) (x y z : X) : ℝ :=
  C x y z + C y x z + C z x y
theorem sym_pull {X Y : Type} (L : Y → X) (C : X → X → X → ℝ)
    (x y z : Y) : tri (fun a b c => C (L a) (L b) (L c)) x y z =
      tri C (L x) (L y) (L z) := rfl

/-- The discrepancy between the two lifts is entirely due to stress. -/
theorem response_difference [Fintype n] (H : Matrix n n ℝ) (a b t z : Matrix n p ℝ)
    (ha : H*a+t = 0) (hb : H*b+t+(z+z) = 0) :
    H*(b-a) = -(z+z) := by
  rw [Matrix.mul_sub, eq_neg_of_add_eq_zero_left ha]
  rw [sub_neg_eq_add]
  exact eq_neg_of_add_eq_zero_left hb

/-- The metric acceleration minimizes the squared image curvature.
The same identity works on stacked columns and at each truncation. -/
theorem extra_energy [Fintype m] [Fintype n] (B : Matrix m n ℝ) (k : Matrix m p ℝ)
    (a b : Matrix n p ℝ) (orth : Bᵀ * (k + B*a) = 0) :
    (k+B*b)ᵀ * (k+B*b) = (k+B*a)ᵀ * (k+B*a) +
      (b-a)ᵀ * (Bᵀ * B) * (b-a) := by
  have h : k+B*b = (k+B*a)+B*(b-a) := by rw [Matrix.mul_sub]; abel
  have o : (k+B*a)ᵀ * B = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose orth
  rw [h, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add _ (k + B*a), Matrix.mul_add (B*(b-a))ᵀ (k + B*a),
      ← Matrix.mul_assoc _ B, o, Matrix.zero_mul, add_zero,
      Matrix.transpose_mul, Matrix.mul_assoc _ Bᵀ, orth, Matrix.mul_zero,
      zero_add]
  simp only [Matrix.mul_assoc]

/-- Orthogonality of discarded terms gives an additive error account. -/
theorem discarded [Fintype m] (U V : Matrix m p ℝ) (h : Uᵀ * V = 0) :
    (U+V)ᵀ * (U+V) = Uᵀ * U + Vᵀ * V := by
  have o : Vᵀ * U = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose h
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      h, o, zero_add, add_zero]

/-- Feedback cost for the scalar fourth-order objective coefficient. -/
theorem square_completion (a b n t : ℝ) (h : n*b+t = 0) :
    (n*a^2+2*t*a) - (n*b^2+2*t*b) = n*(a-b)^2 := by
  rw [eq_neg_of_add_eq_zero_right h]
  ring

/-- The same local-to-global defect test handles every right hand side. -/
theorem frame_error [Fintype m] (F : Matrix m m ℝ) (u : Matrix m p ℝ) (f : Fᵀ = F) :
    (F*u-u)ᵀ * (F*u-u) =
    uᵀ * (F*F) * u - (uᵀ*F*u + uᵀ*F*u) + uᵀ*u := by
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, f, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel
end OSG.Observation
