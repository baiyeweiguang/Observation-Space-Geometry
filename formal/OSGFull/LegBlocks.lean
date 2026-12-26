import OSGFull.LegSlot
noncomputable section
open OSG.Flow Filter Set Matrix
open scoped Topology
namespace OSG.Leg
variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

omit [DecidableEq n] [DecidableEq k] in
theorem primary (W : Block n k) (h : W.PosDef) : W.toBlocks₁₁.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(h.posSemidef.submatrix (Sum.inl : n → n ⊕ k)).isHermitian,?_⟩
  intro x hx
  have he : (Sum.elim x (0 : X k)) ≠ 0 := by
    intro ha
    exact hx (funext fun i => congrFun ha (Sum.inl i))
  have hh := h.dotProduct_mulVec_pos he
  rw [block_view W h,fromBlocks_mulVec] at hh
  have ea : Sum.elim x (0 : X k) ∘ Sum.inl = x := rfl
  have eb : Sum.elim x (0 : X k) ∘ Sum.inr = 0 := rfl
  rw [ea,eb,mulVec_zero,mulVec_zero,add_zero,add_zero] at hh
  simpa [dotProduct,Fintype.sum_sum_type] using hh

theorem block_rank (W : Block n k) (h : W.PosDef) (Z : Matrix n k ℝ)
    (e : W.toBlocks₁₂ = -Z) : (W⁻¹).toBlocks₁₂.rank = Z.rank := by
  let V := W⁻¹
  have hv : V.PosDef := h.inv
  have he : W * V = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit)
  have hD := pivot _ _ _ ((block_view V hv) ▸ hv : (fromBlocks V.toBlocks₁₁ V.toBlocks₁₂
    V.toBlocks₁₂ᵀ V.toBlocks₂₂).PosDef)
  have he' : W.toBlocks₁₁ * V.toBlocks₁₂ + W.toBlocks₁₂ * V.toBlocks₂₂ = 0 := by
    have hr : (1 : Block n k).toBlocks₁₂ = 0 := by
      ext i j
      change (1 : Block n k) (.inl i) (.inr j) = 0
      simp
    have a := congrArg Matrix.toBlocks₁₂ he
    rw [hr,block_view W h,block_view V hv,fromBlocks_multiply,toBlocks_fromBlocks₁₂] at a
    exact a
  rw [e,Matrix.neg_mul,← sub_eq_add_neg] at he'
  change V.toBlocks₁₂.rank = _
  rw [← rank_mul_eq_right_of_isUnit_det W.toBlocks₁₁ _
      ((isUnit_iff_isUnit_det _).mp (primary W h).isUnit),sub_eq_zero.mp he',
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hD.isUnit)]

def left : X (n ⊕ k) →L[ℝ] X n :=
  LinearMap.toContinuousLinearMap ⟨⟨fun x => x ∘ Sum.inl,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def right : X (n ⊕ k) →L[ℝ] X k :=
  LinearMap.toContinuousLinearMap ⟨⟨fun x => x ∘ Sum.inr,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def separate (q : X n → ℝ) (r : X k → ℝ) (x : X (n ⊕ k)) := q (left x)+r (right x)

variable {q : X n → ℝ} {r : X k → ℝ} {S : X (n ⊕ k) → ℝ}

theorem partial_left (hq : ContDiff ℝ 2 q) (hr : ContDiff ℝ 2 r)
    (x : X (n ⊕ k)) (hs : DifferentiableAt ℝ S x) (i : n) :
    row (separate q r - S) x (.inl i) = row q (left x) i - row S x (.inl i) := by
  have hd : HasFDerivAt (separate q r) _ x :=
    (((hq.differentiable (by norm_num) _).hasFDerivAt.comp x (left (n := n) (k := k)).hasFDerivAt).add
      ((hr.differentiable (by norm_num) _).hasFDerivAt.comp x (right (n := n) (k := k)).hasFDerivAt))
  have hl : left (k := k) (Pi.single (.inl i) 1) = Pi.single i 1 := by
    ext j
    change (Pi.single (.inl i) 1 : X (n ⊕ k)) (.inl j) = _
    simp [Pi.single_apply]
  have hr' : right (k := k) (Pi.single (.inl i) 1) = 0 := by
    ext j
    change (Pi.single (.inl i) 1 : X (n ⊕ k)) (.inr j) = 0
    simp
  unfold OSG.Flow.row
  rw [(hd.sub hs.hasFDerivAt).fderiv,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hl,hr',map_zero,add_zero]

end OSG.Leg
