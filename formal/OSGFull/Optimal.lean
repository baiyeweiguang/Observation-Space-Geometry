import OSGFull.Leading
open Matrix OSG.Flow
noncomputable section
namespace OSG.Order
variable {n m p s : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] [Fintype s]

theorem trial_schur (C : Sq p) (B : Matrix m p ℝ) (L : Sq m)
    (Z : Matrix p s ℝ) (W : Matrix s n ℝ)
    (hp : (fromBlocks C Bᵀ B (L*Lᵀ)).PosDef)
    (hw : Wᵀ * (Zᵀ*C*Z) * W = 1) :
    let K := L⁻¹ * (B * Z) * W
    (1-Kᵀ*K).PosDef := by
  let V := Z * W
  have hv : Vᵀ*C*V = 1 := by
    simpa only [V,transpose_mul,Matrix.mul_assoc] using hw
  have hi : Function.Injective V.mulVec := by
    intro x y h
    have e := congrArg (fun a => (Vᵀ*C) *ᵥ a) h
    simpa only [mulVec_mulVec,hv,one_mulVec] using e
  have hs := (positive_reduction C 1 Bᵀ (L*Lᵀ) (by simpa using hp) isUnit_one).2
  have hd : (Vᵀ * (C - Bᵀ*(L*Lᵀ)⁻¹*B) * V).PosDef := by
    simpa [red] using hs.conjTranspose_mul_mul_same hi
  rw [Matrix.mul_sub,Matrix.sub_mul,hv] at hd
  simpa only [V,transpose_mul,Matrix.mul_inv_rev,transpose_nonsing_inv,Matrix.mul_assoc] using hd

set_option maxHeartbeats 500000 in
theorem optimal_compression (C : Sq p) (B : Matrix m p ℝ) (L : Sq m)
    (Z : Matrix p s ℝ) (W : Matrix s n ℝ) (r : ℕ)
    (hp : (fromBlocks C Bᵀ B (L*Lᵀ)).PosDef)
    (hw : Wᵀ * (Zᵀ*C*Z) * W = 1) :
    let K := L⁻¹ * (B * Z) * W
    let h := (gram K).isHermitian
    let U := rot h
    let ρ := fun i => Real.sqrt (h.eigenvalues i)
    let k := min r K.rank
    let P := (K*U) * recip h.eigenvalues k * (K*U)ᵀ
    (∀ i, 0 ≤ ρ i ∧ ρ i < 1) ∧
    (∀ i j, pos n i ≤ pos n j → ρ j ≤ ρ i) ∧ projector P r ∧
    Uᵀ * (Kᵀ*P*K) * U = trunc (fun i => ρ i ^ 2) k ∧
    volume (Kᵀ*P*K) = (∑ i, if (pos n i).val < k then -Real.log (1-ρ i^2) else 0) ∧
    ∀ Q, projector Q r → volume (Kᵀ*Q*K) ≤ volume (Kᵀ*P*K) := by
  let K := L⁻¹ * (B * Z) * W
  let h := (gram K).isHermitian
  let ρ := fun i => Real.sqrt (h.eigenvalues i)
  obtain ⟨hh,hp',he,ha,ho⟩ := compress K (trial_schur C B L Z W hp hw) r
  have heq : (fun i => ρ i ^ 2) = h.eigenvalues :=
    funext fun i => Real.sq_sqrt (hh i).1
  refine ⟨fun i => ⟨Real.sqrt_nonneg _,?_⟩,fun i j hij =>
    Real.sqrt_le_sqrt (h.eigenvalues₀_antitone hij),hp',?_,?_,ho⟩
  · change ρ i < 1
    have e : ρ i ^ 2 = h.eigenvalues i := congrFun heq i
    nlinarith [(hh i).2]
  · exact he.trans (congrArg (fun z => trunc z (min r K.rank)) heq.symm)
  · refine ha.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have e : ρ i ^ 2 = h.eigenvalues i := congrFun heq i
    change -Real.log (1-leading h.eigenvalues (min r K.rank) i) =
      if (pos n i).val < min r K.rank then -Real.log (1-ρ i^2) else 0
    unfold leading
    split <;> simp [e]
end OSG.Order
