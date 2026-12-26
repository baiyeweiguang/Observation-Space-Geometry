import OSGFull.LogVolume
open Matrix
noncomputable section
namespace OSG.Order
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

omit [DecidableEq n] in
theorem gram (K : Matrix m n ℝ) : (Kᵀ*K).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self K

def projector (P : Sq m) (r : ℕ) := Pᵀ = P ∧ P*P=P ∧ P.rank ≤ r

omit [DecidableEq n] in
theorem projected (K : Matrix m n ℝ) (P : Sq m) (r : ℕ) (h : projector P r) :
    (Kᵀ*P*K).PosSemidef ∧ (Kᵀ*P*K).rank ≤ r ∧
      ∀ x, x ⬝ᵥ (Kᵀ*P*K) *ᵥ x ≤ x ⬝ᵥ (Kᵀ*K) *ᵥ x := by
  have he : (P*K)ᵀ * (P*K) = Kᵀ*P*K := by
    rw [transpose_mul,h.1,← Matrix.mul_assoc,Matrix.mul_assoc Kᵀ P P,h.2.1]
  refine ⟨he ▸ gram (P*K),
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h.2.2),fun x => ?_⟩
  let u := K *ᵥ x
  have hx : 0 ≤ (u-P *ᵥ u) ⬝ᵥ (u-P *ᵥ u) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hv : (P *ᵥ u) ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ u := by
    rw [dotProduct_mulVec,← mulVec_transpose,h.1,mulVec_mulVec,h.2.1,dotProduct_comm]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,dotProduct_comm (P *ᵥ u) u] at hx
  rw [Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec x,← mulVec_transpose,transpose_transpose,dotProduct_mulVec x,
      ← mulVec_transpose,transpose_transpose]
  change u ⬝ᵥ P *ᵥ u ≤ u ⬝ᵥ u
  linarith

def trunc (x : n → ℝ) (r : ℕ) : Sq n := diagonal (leading x r)
def recip (x : n → ℝ) (r : ℕ) : Sq n := diagonal (fun i => (leading x r i)⁻¹)

theorem cap (x : n → ℝ) (r : ℕ) :
    (recip x r).rank ≤ r ∧ recip x r * diagonal x * recip x r = recip x r ∧
    diagonal x * recip x r * diagonal x = trunc x r := by
  refine ⟨?_,?_,?_⟩
  · rw [recip,rank_diagonal]
    let S := {i // (leading x r i)⁻¹ ≠ 0}
    let f : S → Fin r := fun i => ⟨(pos n i.1).val,by
      by_contra h
      exact i.2 (by simp [leading,h])⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext
      ((pos n).injective (Fin.ext (congrArg (fun u : Fin r => u.val) he)))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  · rw [recip,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      simp only [leading]; split <;> by_cases hx : x i = 0 <;> simp [hx])
  · rw [trunc,recip,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by
      simp only [leading]; split <;> simp)

theorem compress (K : Matrix m n ℝ) (hp : (1-Kᵀ*K).PosDef) (r : ℕ) :
    let h := (gram K).isHermitian
    let U := rot h
    let x := h.eigenvalues
    let b := min r K.rank
    let P := (K*U) * recip x b * (K*U)ᵀ
    (∀ i, 0 ≤ x i ∧ x i < 1) ∧ projector P r ∧
    Uᵀ * (Kᵀ*P*K) * U = trunc x b ∧
    volume (Kᵀ*P*K) = price x b ∧
    ∀ Q, projector Q r → volume (Kᵀ*Q*K) ≤ volume (Kᵀ*P*K) := by
  let h := (gram K).isHermitian
  let U := rot h
  let x := h.eigenvalues
  let b := min r K.rank
  let V := K*U
  let D := recip x b
  let P := V*D*Vᵀ
  have hd : Vᵀ*V = diagonal x := by
    unfold V
    rw [transpose_mul,Matrix.mul_assoc Uᵀ,← Matrix.mul_assoc Kᵀ,← Matrix.mul_assoc Uᵀ]
    exact (axes h).2.2
  have hc := cap x b
  have hs : Pᵀ=P := by simp only [P,D,recip,transpose_mul,transpose_transpose,diagonal_transpose,
    Matrix.mul_assoc]
  have hi : P*P=P := by
    have he : P * P = V*(D*(Vᵀ*V)*D)*Vᵀ := by simp only [P,Matrix.mul_assoc]
    rw [he,hd,hc.2.1]
  have hr : P.rank ≤ r := (rank_mul_le_left _ _).trans ((rank_mul_le_right V D).trans
    (hc.1.trans (min_le_left _ _)))
  have he : Uᵀ * (Kᵀ*P*K) * U = trunc x b := by
    calc
      _ = (Vᵀ * V)*D*(Vᵀ * V) := by simp only [P,V,transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hd];exact hc.2.2
  have hl : ∀ i, x i < 1 := below h hp
  have hv : volume (Kᵀ*P*K) = price x b := by
    apply log_sum _ U _ (axes h).2.1 he
    intro i
    unfold leading
    split
    · exact hl i
    · norm_num
  refine ⟨fun i => ⟨(gram K).eigenvalues_nonneg i,hl i⟩,⟨hs,hi,hr⟩,he,hv,fun Q hq => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := projected K Q r hq
  have hu := extremum h₁ (gram K) hp r h₂ h₃
  rw [rank_transpose_mul_self] at hu
  exact hu.trans_eq hv.symm
end OSG.Order
