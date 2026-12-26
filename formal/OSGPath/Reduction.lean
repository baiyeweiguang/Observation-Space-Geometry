import OSGPath.Private
noncomputable section
open Matrix
namespace OSG.Flow
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] [DecidableEq k] in
theorem pivot (C : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ)
    (ha : (fromBlocks C B Bᵀ D).PosDef) : D.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(ha.posSemidef.submatrix (Sum.inr : k → n ⊕ k)).isHermitian,?_⟩
  intro x hx
  have he : (Sum.elim (0 : n → ℝ) x) ≠ 0 := by
    intro h
    exact hx (funext fun i => congrFun h (Sum.inr i))
  have h := ha.dotProduct_mulVec_pos he
  rw [fromBlocks_mulVec] at h
  have ea : Sum.elim (0 : n → ℝ) x ∘ Sum.inl = 0 := rfl
  have eb : Sum.elim (0 : n → ℝ) x ∘ Sum.inr = x := rfl
  rw [ea,eb,mulVec_zero,mulVec_zero,zero_add,zero_add] at h
  simpa [dotProduct,Fintype.sum_sum_type] using h

theorem reduction (C T : Matrix n n ℝ) (B : Matrix n k ℝ) (D V : Matrix k k ℝ)
    (U : Matrix k n ℝ) (c : X n) (a : X k)
    (ha : (fromBlocks C B Bᵀ D).PosDef) (ht : IsUnit T) (hv : IsUnit V) :
    let A := fromBlocks C B Bᵀ D
    let b := Sum.elim c a
    let S := red C T B D
    let h := rhs T B D c a
    D.PosDef ∧ IsUnit S ∧
    b ⬝ᵥ A⁻¹ *ᵥ b = a ⬝ᵥ D⁻¹ *ᵥ a + h ⬝ᵥ S⁻¹ *ᵥ h ∧
    ∀ q u,
      let w := recovery T B D V U a q
      let z := V *ᵥ (u-w)
      D *ᵥ (U *ᵥ q + V *ᵥ w) = a - Bᵀ *ᵥ (T *ᵥ q) ∧
      Query.score A b (Sum.elim (T *ᵥ q) (U *ᵥ q + V *ᵥ u)) =
        a ⬝ᵥ D⁻¹ *ᵥ a + Query.score S h q - z ⬝ᵥ D *ᵥ z ∧
      (z ⬝ᵥ D *ᵥ z = 0 ↔ u = w) := by
  have hd := pivot C B D ha
  letI : Invertible D := hd.isUnit.invertible
  have hs : IsUnit (red C T B D) := by
    have hu := (isUnit_iff_isUnit_det _).mp ha.isUnit
    rw [det_fromBlocks₂₂,invOf_eq_nonsing_inv] at hu
    have hT := (isUnit_iff_isUnit_det _).mp ht
    rw [red,isUnit_iff_isUnit_det,det_mul,det_mul,det_transpose]
    exact (hT.mul (isUnit_of_mul_isUnit_right hu)).mul hT
  refine ⟨hd,hs,?_,moving C T B D V U c a hd hv⟩
  let A := fromBlocks C B Bᵀ D
  let b := Sum.elim c a
  let d := A⁻¹ *ᵥ b
  have had : A *ᵥ d = b := by
    unfold d
    rw [mulVec_mulVec,mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp ha.isUnit),one_mulVec]
  have e := eliminate C T B D c a d hd ht had
  have hq := congrArg ((red C T B D)⁻¹).mulVec e.1
  rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs),one_mulVec] at hq
  exact e.2.trans (by rw [hq])
end OSG.Flow
