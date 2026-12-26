import OSGFull.Modes
open Matrix
noncomputable section
namespace OSG.Modes
variable {n k r ι : Type} [Fintype n] [Fintype k] [Fintype r] [Fintype ι]
   [DecidableEq n] [DecidableEq k] [DecidableEq r] [DecidableEq ι]

def response (S L : Matrix n n ℝ) (Z : Matrix n k ℝ) :=
  L⁻¹ * (S*Z-(L*Lᵀ)*Z)

def localColumn (idx : n → ι) (B : Matrix n k ℝ) (i : ι) (j : k) (a : n) :=
  if idx a = i then B a j else 0

/-- A block QR, specified by the span of each local set of whitened columns. -/
def GroupBasis (idx : n → ι) (B : Matrix n k ℝ) (Q : Matrix n r ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ ∀ i j, ∃ c, Q *ᵥ c = localColumn idx B i j

omit [DecidableEq k] [Fintype k] in
theorem response_equation (S L : Matrix n n ℝ) (Z : Matrix n k ℝ)
    (hL : IsUnit L) :
    (1-L⁻¹*S*(L⁻¹)ᵀ)*(Lᵀ*Z) = -response S L Z := by
  have hi := nonsing_inv_mul L ((isUnit_iff_isUnit_det _).mp hL)
  have ht : (L⁻¹)ᵀ*Lᵀ = 1 := by
    rw [← transpose_mul,mul_nonsing_inv L ((isUnit_iff_isUnit_det _).mp hL),transpose_one]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc _ (L⁻¹)ᵀ,
    ← Matrix.mul_assoc (L⁻¹)ᵀ,ht,Matrix.one_mul,response,Matrix.mul_sub,
    ← Matrix.mul_assoc L⁻¹ (L*Lᵀ),← Matrix.mul_assoc L⁻¹ L,hi,Matrix.one_mul,
    neg_sub,Matrix.mul_assoc]

theorem response_modes (S L : Matrix n n ℝ) (Z : Matrix n k ℝ) (idx : n → ι)
    (Q : Matrix n r ℝ) (hs : S.PosDef) (hL : IsUnit L)
    (hb : GroupBasis idx (response S L Z) Q) :
    let F := L⁻¹*S*(L⁻¹)ᵀ
    let T := Lᵀ*Z
    let E := 1-F
    let P := Q*Qᵀ
    let Y := E*T
    let D := Qᵀ*Y
    let C := Qᵀ*E*Q
    Y = Q*D ∧
    (∀ A : Matrix k k ℝ, (1-P)*T*(1-A) = (1-P)*(F*T-T*A)) ∧
    (∀ A : Matrix k k ℝ, ∀ ha : A.IsHermitian, ∀ δ b : ℝ, 0 < δ →
       (∀ i, δ ≤ |1-ha.eigenvalues i|) → bounded (F*T-T*A) b → bounded ((1-P)*T) (b/δ)) ∧
    Tᵀ*E^2*T = Dᵀ*D ∧ Tᵀ*E^3*T = Dᵀ*C*D ∧
    Tᵀ*E^4*T - Dᵀ*C^2*D = ((1-P)*E*Y)ᵀ*((1-P)*E*Y) ∧
    (Tᵀ*E^4*T - Dᵀ*C^2*D).PosSemidef := by
  intro F T E P Y D C
  have hf : Fᵀ = F := by
    have ht : Sᵀ = S := by simpa using hs.isHermitian.eq
    simp only [F,transpose_mul,transpose_transpose,ht,Matrix.mul_assoc]
  have hu (j : k) : ∃ v, Q *ᵥ v = ((1-F)*T).col j := by
    choose c he using fun i => hb.2 i j
    refine ⟨-(∑ i, c i),?_⟩
    have heq : (1-F)*T = -response S L Z := response_equation S L Z hL
    rw [heq,mulVec_neg,Matrix.mulVec_sum]
    simp_rw [he]
    funext a
    simp [Finset.sum_apply,localColumn,Matrix.col]
  obtain ⟨hy,hritz,hall⟩ := batch F T Q hf hb.1 hu
  exact ⟨hy,hritz,fun A ha δ b hp hd h => ritz_bound A ha δ b hp hd Q hb.1 _ _ (hritz A) h,hall⟩
end OSG.Modes
