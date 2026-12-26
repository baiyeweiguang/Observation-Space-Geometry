import OSGPath.Allocation
import OSGPath.Reduction
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

theorem positive_reduction (C T : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ)
    (ha : (fromBlocks C B Bᵀ D).PosDef) (ht : IsUnit T) :
    D.PosDef ∧ (red C T B D).PosDef := by
  have hd := pivot C B D ha
  letI : Invertible D := hd.isUnit.invertible
  have hs : (C - B * D⁻¹ * Bᵀ).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₂₂ C B hd).mp (by simpa using ha.posSemidef)
  have hp : (C - B * D⁻¹ * Bᵀ).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hs.isHermitian,?_⟩
    intro x hx
    let z := -(D⁻¹ *ᵥ (Bᵀ *ᵥ x))
    have he : Sum.elim x z ≠ 0 := by
      intro h
      exact hx (funext fun i => congrFun h (Sum.inl i))
    have h := ha.dotProduct_mulVec_pos he
    have hz : Bᵀ *ᵥ x + D *ᵥ z = 0 := by
      unfold z
      rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det D).mp hd.isUnit),
        one_mulVec,add_neg_cancel]
    rw [fromBlocks_mulVec,show Sum.elim x z ∘ Sum.inl = x from rfl,
      show Sum.elim x z ∘ Sum.inr = z from rfl,hz] at h
    have hh : (Sum.elim x z) ⬝ᵥ (Sum.elim (C *ᵥ x + B *ᵥ z) (0:X k)) =
        x ⬝ᵥ (C *ᵥ x + B *ᵥ z) + z ⬝ᵥ (0:X k) := by
      unfold dotProduct
      rw [Fintype.sum_sum_type]
      rfl
    simp only [star_trivial] at h ⊢
    rw [hh,dotProduct_zero,add_zero] at h
    rw [Matrix.sub_mulVec]
    simpa only [z,mulVec_neg,sub_eq_add_neg,← mulVec_mulVec] using h
  exact ⟨hd,by simpa [red] using hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ht)⟩

theorem stationary_graph_and_gain [Nonempty n]
    (f : X (n ⊕ k) → X m) (y v : X m) (u : ℝ × X (n ⊕ k))
    (C T M : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ)
    (c : X n) (a : X k)
    (hf : ContDiffAt ℝ 4 f u.2) (hg : G f y v u = 0) (hA : (A f y v u).PosDef)
    (hb : b f v u.2 = Sum.elim c a)
    (hblock : A f y v u = fromBlocks C B Bᵀ D)
    (hT : IsUnit T) (hM : M.PosDef) :
    let S := red C T B D
    let h := rhs T B D c a
    D.PosDef ∧ S.PosDef ∧ (∃ R, IsUnit R ∧ Rᵀ * R = S) ∧
    ∃ x : ℝ → X (n ⊕ k), x u.1 = u.2 ∧ ContDiffAt ℝ 3 x u.1 ∧
      (∀ᶠ t in 𝓝 u.1, G f y v (t,x t) = 0) ∧
      (∀ᶠ p in 𝓝 u, G f y v p = 0 → x p.1 = p.2) ∧
      A f y v u *ᵥ deriv x u.1 = b f v u.2 ∧
      (let q := T⁻¹ *ᵥ (deriv x u.1 ∘ Sum.inl)
       S *ᵥ q = h ∧ ∀ w : X n,
        HasDerivAt (Path.finalLoss (f ∘ x) y v)
          (-((1-u.1)*(a ⬝ᵥ D⁻¹ *ᵥ a + Query.score S h w + gap S q w))) u.1 ∧
        (let e := h - S *ᵥ w
         let t := beta S M e
         e ≠ 0 → (∀ r, gain S M h w r ≤ gain S M h w t) ∧
           0 < gap S q w ∧
           Real.exp (-Certificate.defect (M*S)) ≤ gain S M h w t / gap S q w)) := by
  obtain ⟨hD,hS⟩ := positive_reduction C T B D (by rwa [← hblock]) hT
  obtain ⟨R,hR,hfac⟩ := Certificate.gram _ hS
  exact ⟨hD,hS,⟨R,hR,hfac⟩,path_to_gain f y v u C T R M B D c a hf hg hA hb hblock hD hT hR hfac hM⟩
end OSG.Flow
