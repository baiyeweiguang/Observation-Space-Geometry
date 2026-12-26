import OSGFull.LeviCivita
noncomputable section
open Matrix OSG.Flow
namespace OSG.Assembly
variable {n k p r s : Type} [Fintype n] [Fintype k] [Fintype p] [Fintype r] [Fintype s]
    [DecidableEq k] [DecidableEq s]

def reaction (N : Matrix n n ℝ) (X : Matrix n p ℝ) (Y : Matrix n k ℝ) :=
  (Yᵀ*N*Y)⁻¹ * (Yᵀ*N*X)
def lift (N : Matrix n n ℝ) (X : Matrix n p ℝ) (Y : Matrix n k ℝ) :=
  X - Y * reaction N X Y

omit [Fintype p] in
theorem horizontal (N : Matrix n n ℝ) (X : Matrix n p ℝ) (Y : Matrix n k ℝ)
    (h : (Yᵀ*N*Y).PosDef) : Yᵀ*N*lift N X Y = 0 := by
  rw [lift,Matrix.mul_sub,← Matrix.mul_assoc,reaction,← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit),Matrix.one_mul,sub_self]

omit [Fintype p] in
theorem unique (N : Matrix n n ℝ) (X : Matrix n p ℝ) (Y : Matrix n k ℝ)
    (Z : Matrix k p ℝ) (h : (Yᵀ*N*Y).PosDef) (hz : Yᵀ*N*(X-Y*Z) = 0) :
    X - Y*Z = lift N X Y := by
  rw [Matrix.mul_sub,← Matrix.mul_assoc,sub_eq_zero] at hz
  rw [lift,reaction,hz,← Matrix.mul_assoc (Yᵀ*N*Y)⁻¹,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.isUnit),
    Matrix.one_mul]

def cols (Y : Matrix n k ℝ) (Z : Matrix n s ℝ) : Matrix n (k ⊕ s) ℝ :=
  Matrix.of fun i => Sum.elim (Y i) (Z i)
def rows (Y : Matrix k r ℝ) (Z : Matrix s r ℝ) : Matrix (k ⊕ s) r ℝ :=
  Matrix.of (Sum.elim Y Z)

omit [Fintype n] [Fintype r] [DecidableEq k] [DecidableEq s] in
theorem joined (Y : Matrix n k ℝ) (Z : Matrix n s ℝ)
    (A : Matrix k r ℝ) (B : Matrix s r ℝ) : cols Y Z * rows A B = Y*A+Z*B := by
  ext i j
  simp [cols,rows,Matrix.mul_apply,Fintype.sum_sum_type]

omit [Fintype k] [Fintype s] [Fintype r] [DecidableEq k] [DecidableEq s] in
theorem constraints (N : Matrix n n ℝ) (Y : Matrix n k ℝ) (Z : Matrix n s ℝ)
    (U : Matrix n r ℝ) (hy : Yᵀ*N*U=0) (hz : Zᵀ*N*U=0) :
    (cols Y Z)ᵀ*N*U = 0 := by
  rw [Matrix.mul_assoc] at hy hz ⊢
  ext (i|i) j
  · exact congrArg (fun A : Matrix k r ℝ => A i j) hy
  · exact congrArg (fun A : Matrix s r ℝ => A i j) hz

omit [Fintype r] in
theorem composition (N : Matrix n n ℝ) (X : Matrix n p ℝ) (Y : Matrix n k ℝ)
    (U : Matrix p r ℝ) (V : Matrix p s ℝ)
    (h₁ : (Yᵀ*N*Y).PosDef)
    (h₂ : (Vᵀ * ((lift N X Y)ᵀ * N * lift N X Y) * V).PosDef)
    (h : ((cols Y (X*V))ᵀ * N * cols Y (X*V)).PosDef) :
    let L := lift N X Y
    let H := lift (Lᵀ*N*L) U V
    L*H = lift N (X*U) (cols Y (X*V)) := by
  let L := lift N X Y
  let H := lift (Lᵀ*N*L) U V
  let A := reaction N X Y
  let B := reaction (Lᵀ*N*L) U V
  let W := cols Y (X*V)
  have e : L * H = X*U - W*rows (A*H) B := by
    rw [show W = _ from (rfl : W = cols Y (X*V)),joined]
    change (X-Y*A)*H = _
    rw [Matrix.sub_mul,Matrix.mul_assoc,show X*H=X*U-(X*V)*B from by
      change X*(U-V*B) = _
      rw [Matrix.mul_sub,Matrix.mul_assoc]]
    abel
  have hy := horizontal N X Y h₁
  have hv := horizontal (Lᵀ*N*L) U V h₂
  have hy' : Yᵀ*N*(L*H)=0 := by rw [← Matrix.mul_assoc,hy,Matrix.zero_mul]
  have hx : (X*V)ᵀ*N*(L*H)=0 := by
    have hm : Lᵀ*N*(L*H) = Xᵀ*N*(L*H) := by
      change (X-Y*A)ᵀ*N*(L*H) = _
      rw [transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc Aᵀ,
        Matrix.mul_assoc Aᵀ,hy',Matrix.mul_zero,sub_zero]
    rw [transpose_mul, Matrix.mul_assoc Vᵀ,Matrix.mul_assoc Vᵀ,← hm]
    simpa only [H,Matrix.mul_assoc] using hv
  change L*H = _
  rw [e]
  apply unique _ _ _ _ h
  rw [← e]
  exact constraints N Y (X*V) _ hy' hx
end OSG.Assembly
