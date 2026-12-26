import OSGPath.EndToEnd
import OSGPath.Relative
noncomputable section
open Matrix
namespace OSG.Flow
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem congruence (A R : Matrix n n ℝ) (b : X n) (ha : A.PosDef) (hr : IsUnit R) :
    R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ (Rᵀ *ᵥ b)) = A⁻¹ *ᵥ b ∧
    Rᵀ *ᵥ b ⬝ᵥ (Rᵀ * A * R)⁻¹ *ᵥ (Rᵀ *ᵥ b) = b ⬝ᵥ A⁻¹ *ᵥ b := by
  have hp : (Rᵀ*A*R).PosDef := by
    simpa using ha.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hr)
  have hrt := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det Rᵀ).mpr
      (by rw [det_transpose];exact (Matrix.isUnit_iff_isUnit_det R).mp hr))
  have hd : R *ᵥ ((Rᵀ * A * R)⁻¹ *ᵥ (Rᵀ *ᵥ b)) = A⁻¹ *ᵥ b := by
    apply Matrix.mulVec_injective_of_isUnit ha.isUnit
    apply hrt
    rw [mulVec_mulVec _ A A⁻¹,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha.isUnit),
      one_mulVec,mulVec_mulVec _ Rᵀ A,mulVec_mulVec _ (Rᵀ*A) R,
      mulVec_mulVec _ (Rᵀ*A*R) _,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit),one_mulVec]
  exact ⟨hd,by rw [mulVec_transpose,← dotProduct_mulVec,← mulVec_transpose,hd]⟩

def recovery (T : Matrix n n ℝ) (B : Matrix n k ℝ) (D V : Matrix k k ℝ)
    (U : Matrix k n ℝ) (a : X k) (q : X n) :=
  V⁻¹ *ᵥ (D⁻¹ *ᵥ (a - Bᵀ *ᵥ (T *ᵥ q)) - U *ᵥ q)

omit [DecidableEq n] in
theorem moving (C T : Matrix n n ℝ) (B : Matrix n k ℝ) (D V : Matrix k k ℝ)
    (U : Matrix k n ℝ) (c : X n) (a : X k)
    (hd : D.PosDef) (hv : IsUnit V) (q : X n) (u : X k) :
    let w := recovery T B D V U a q
    let x := T *ᵥ q
    let p := U *ᵥ q + V *ᵥ u
    let z := V *ᵥ (u-w)
    D *ᵥ (U *ᵥ q + V *ᵥ w) = a - Bᵀ *ᵥ x ∧
    Query.score (fromBlocks C B Bᵀ D) (Sum.elim c a) (Sum.elim x p) =
      a ⬝ᵥ D⁻¹ *ᵥ a + Query.score (red C T B D) (rhs T B D c a) q - z ⬝ᵥ D *ᵥ z ∧
    (z ⬝ᵥ D *ᵥ z = 0 ↔ u = w) := by
  let w := recovery T B D V U a q
  let x := T *ᵥ q
  let p := U *ᵥ q + V *ᵥ u
  let z := V *ᵥ (u-w)
  let r := a - Bᵀ *ᵥ x
  have hw : V *ᵥ w = D⁻¹ *ᵥ r - U *ᵥ q := by
    unfold w recovery
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hv),one_mulVec]
  have hz : z = p - D⁻¹ *ᵥ r := by unfold z p;rw [mulVec_sub,hw]; abel
  have h0 : D *ᵥ D⁻¹ *ᵥ r = r := by
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hd.isUnit),one_mulVec]
  refine ⟨?_,?_,?_⟩
  · change D *ᵥ (U *ᵥ q + V *ᵥ w) = r
    rw [hw,add_sub_cancel,h0]
  · have hsym : Dᵀ = D := by simpa using hd.isHermitian.eq
    have hinv : (D⁻¹)ᵀ = D⁻¹ := by simpa using hd.inv.isHermitian.eq
    have hsc : Query.score (fromBlocks C B Bᵀ D) (Sum.elim c a) (Sum.elim x p) =
        2*(c ⬝ᵥ x + a ⬝ᵥ p) -
        (x ⬝ᵥ (C *ᵥ x + B *ᵥ p) + p ⬝ᵥ (Bᵀ *ᵥ x + D *ᵥ p)) := by
      rw [Query.score,fromBlocks_mulVec]
      simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      rfl
    have het : Query.score (red C T B D) (rhs T B D c a) q =
        2*((c - B *ᵥ D⁻¹ *ᵥ a) ⬝ᵥ x) - x ⬝ᵥ (C *ᵥ x - B *ᵥ D⁻¹ *ᵥ Bᵀ *ᵥ x) := by
      rw [Query.score,red,rhs, ← mulVec_mulVec, ← mulVec_mulVec,
        mulVec_transpose, ← dotProduct_mulVec,dotProduct_comm q,mulVec_transpose,
        ← dotProduct_mulVec,Matrix.sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_comm (C *ᵥ _ - _) (T *ᵥ q)]
    change Query.score _ _ (Sum.elim x p) = _ + _ - z ⬝ᵥ D *ᵥ z
    rw [hsc,het,hz,mulVec_sub D,h0]
    have hc (y : X k) : x ⬝ᵥ B *ᵥ y = Bᵀ *ᵥ x ⬝ᵥ y := by
      rw [dotProduct_mulVec,mulVec_transpose]
    simp only [dotProduct_sub,sub_dotProduct,dotProduct_add]
    rw [Query.symmetry D hsym (D⁻¹ *ᵥ r) p,h0,dotProduct_comm (B *ᵥ _),hc,hc,hc]
    unfold r
    simp only [mulVec_sub,dotProduct_sub,sub_dotProduct]
    rw [dotProduct_comm (D⁻¹ *ᵥ a) a,dotProduct_comm (D⁻¹ *ᵥ a) (Bᵀ *ᵥ x),
      dotProduct_comm (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) a,Query.symmetry D⁻¹ hinv a (Bᵀ *ᵥ x),
      dotProduct_comm (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) (Bᵀ *ᵥ x),dotProduct_comm p a,dotProduct_comm p (Bᵀ *ᵥ x)]
    ring
  · change z ⬝ᵥ D *ᵥ z = 0 ↔ u = w
    constructor
    · intro h
      by_contra hne
      have hn : z ≠ 0 := fun e => hne (sub_eq_zero.mp
        (mulVec_injective_of_isUnit hv (e.trans (mulVec_zero V).symm)))
      exact (show 0 < z ⬝ᵥ D *ᵥ z by simpa using hd.dotProduct_mulVec_pos hn).ne' h
    · intro h
      simp [z,h]
end OSG.Flow
