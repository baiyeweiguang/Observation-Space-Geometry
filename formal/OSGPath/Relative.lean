import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

noncomputable section
namespace OSG.Relative
open Matrix
variable {n m r : Type} [Fintype n] [Fintype m]

/-- K solves the homogeneous point stationarity equation. U accounts for
motion of the point anchor. V is the chart's local point derivative. -/
theorem schur_chart (A T : Matrix n n ℝ) (B : Matrix n m ℝ) (D V : Matrix m m ℝ)
    (K U L : Matrix m n ℝ) (hk : Bᵀ + D*K=0) (hl : U + V*L=K*T) :
    (Tᵀ*A+Uᵀ*Bᵀ)*T + (Tᵀ*B+Uᵀ*D)*(U+V*L) = Tᵀ*(A+B*K)*T := by
  rw [hl]
  have h := congrArg (fun X : Matrix m n ℝ => Uᵀ*X*T) hk
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Matrix.zero_mul] at h ⊢
  rw [← add_zero (Tᵀ * (A * T) + Tᵀ * (B * (K * T))), ← h]
  abel

/-- Affine part of the elimination: the point shift is constant at fixed camera. -/
theorem rhs_chart (T : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ)
    (U : Matrix m n ℝ) (X : Matrix m r ℝ) (b : Matrix n r ℝ) :
    (Tᵀ*b+Uᵀ*(D*X))-(Tᵀ*B+Uᵀ*D)*X=Tᵀ*(b-B*X) := by
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

omit [Fintype m] in
theorem intertwine [DecidableEq n] (T J S M : Matrix n n ℝ) (h : T*J=1) :
    T*((J*M*Jᵀ)*(Tᵀ*S*T))=(M*S)*T := by
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_one] at ht
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T J, h, Matrix.one_mul, ← Matrix.mul_assoc Jᵀ Tᵀ, ht, Matrix.one_mul]

omit [Fintype m] in
theorem invariant_pairing [DecidableEq n] (T J M : Matrix n n ℝ) (b : Matrix n r ℝ)
    (h : T*J=1) : (Tᵀ*b)ᵀ*((J*M*Jᵀ)*(Tᵀ*b))=bᵀ*(M*b) := by
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_one] at ht
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T J, h, Matrix.one_mul, ← Matrix.mul_assoc Jᵀ Tᵀ, ht, Matrix.one_mul]

/-- Exact solution on a pair of whitened faces, no global factorization. -/
theorem paired [DecidableEq n] (C : Matrix n m ℝ) (H : Matrix n n ℝ)
    (a : Matrix m r ℝ) (b : Matrix n r ℝ) (h : (1-C*Cᵀ)*H=1) :
    let y := H*(b-C*a)
    let x := a-Cᵀ*y
    x+Cᵀ*y=a ∧ C*x+y=b := by
  dsimp only
  refine ⟨by abel, ?_⟩
  have e := congrArg (fun X : Matrix n n ℝ => X*(b-C*a)) h
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at e
  rw [Matrix.mul_sub, sub_add_eq_add_sub, add_sub_assoc, e]
  abel

omit [Fintype n] [Fintype m] in
theorem independent {ι : Type} (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, min (a i) (b i)) ≤ min (∑ i ∈ I, a i) (∑ i ∈ I, b i) := by
  exact le_min (Finset.sum_le_sum fun i _ => min_le_left _ _)
    (Finset.sum_le_sum fun i _ => min_le_right _ _)

/-- Finite actions can be selected independently at a fixed camera state. -/
theorem two_tracks (a b c d : ℝ) :
    min a b + min c d ≤ min (a+c) (b+d) := by
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

end OSG.Relative

