import OSGPath.Observation
import OSGPath.Moments
import OSGPath.Transport
import OSGPath.Condition
noncomputable section
open Matrix
namespace OSG.Modes
variable {n r k : Type} [Fintype n] [Fintype r] [Fintype k]
    [DecidableEq n] [DecidableEq r] [DecidableEq k]

/-- Squared Euclidean operator norm bound, expressed on all vectors. -/
def bounded (R : Matrix n k ℝ) (b : ℝ) : Prop :=
  ∀ x, (R *ᵥ x) ⬝ᵥ R *ᵥ x ≤ b^2 * (x ⬝ᵥ x)

omit [DecidableEq n] [DecidableEq k] in
theorem projected_norm (Q : Matrix n r ℝ) (hQ : Qᵀ*Q = 1) (u : n → ℝ) :
    (u - Q *ᵥ Qᵀ *ᵥ u) ⬝ᵥ (u - Q *ᵥ Qᵀ *ᵥ u) ≤ u ⬝ᵥ u := by
  let w := Qᵀ *ᵥ u
  have hv : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hQ,one_mulVec]
  have hu : u ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by rw [dotProduct_mulVec,← mulVec_transpose]
  have hn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  change (u - Q *ᵥ w) ⬝ᵥ (u-Q *ᵥ w) ≤ _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hu,dotProduct_comm (Q *ᵥ w) u,hu]
  linarith

theorem singular_gap (A : Matrix k k ℝ) (h : A.IsHermitian) (δ : ℝ) (hp : 0 < δ)
    (hd : ∀ i, δ ≤ |1 - h.eigenvalues i|) (x : k → ℝ) :
    δ^2 * (x ⬝ᵥ x) ≤ ((1-A) *ᵥ x) ⬝ᵥ (1-A) *ᵥ x := by
  let U : Matrix k k ℝ := h.eigenvectorUnitary
  let a := h.eigenvalues
  have ho : U * Uᵀ = 1 := by
    simpa only [U,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = diagonal a := by
    simpa only [U,a,Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using h.conjStarAlgAut_star_eigenvectorUnitary
  have hu (x : k → ℝ) : (Uᵀ *ᵥ x) ⬝ᵥ Uᵀ *ᵥ x = x ⬝ᵥ x := by
    rw [mulVec_transpose U x,← dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,one_mulVec]
  let v := Uᵀ *ᵥ x
  have he : Uᵀ *ᵥ (A *ᵥ x) = diagonal a *ᵥ v := by
    unfold v
    rw [← hdiag,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc _ U,ho,Matrix.mul_one]
  rw [← hu x,← hu ((1-A) *ᵥ x),Matrix.sub_mulVec,one_mulVec,mulVec_sub,he]
  change δ^2 * (v ⬝ᵥ v) ≤ (v - diagonal a *ᵥ v) ⬝ᵥ (v - diagonal a *ᵥ v)
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : δ^2 ≤ (1-a i)^2 := by simpa [a] using pow_le_pow_left₀ hp.le (hd i) 2
  rw [Pi.sub_apply,mulVec_diagonal]
  convert mul_le_mul_of_nonneg_right hi (mul_self_nonneg (v i)) using 1
  ring

theorem ritz_bound (A : Matrix k k ℝ) (h : A.IsHermitian) (δ b : ℝ) (hp : 0 < δ)
    (hd : ∀ i, δ ≤ |1 - h.eigenvalues i|) (Q : Matrix n r ℝ) (hQ : Qᵀ * Q = 1)
    (V R : Matrix n k ℝ) (he : V*(1-A) = (1-Q*Qᵀ)*R) (hb : bounded R b) :
    bounded V (b/δ) := by
  have hi : IsUnit (1-A) := by
    apply mulVec_injective_iff_isUnit.mp
    intro u w hh
    have z := singular_gap A h δ hp hd (u-w)
    rw [mulVec_sub,hh,sub_self,zero_dotProduct] at z
    have he' := nonpos_of_mul_nonpos_right z (pow_pos hp 2)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm he'
      (Finset.sum_nonneg fun i _ => mul_self_nonneg ((u-w) i))))
  intro x
  let y := (1-A)⁻¹ *ᵥ x
  have hy : (1-A) *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hi),one_mulVec]
  have hv : V *ᵥ x = R *ᵥ y - Q *ᵥ Qᵀ *ᵥ R *ᵥ y := by
    calc
      V *ᵥ x = V *ᵥ (1-A) *ᵥ y := by rw [hy]
      _ = _ := by rw [mulVec_mulVec,he,← mulVec_mulVec,Matrix.sub_mulVec,one_mulVec,← mulVec_mulVec]
  have hg := singular_gap A h δ hp hd y
  rw [hy] at hg
  rw [hv]
  refine (projected_norm Q hQ _).trans ((hb y).trans ?_)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg b)]

set_option maxHeartbeats 600000 in
theorem batch (F : Matrix n n ℝ) (T : Matrix n k ℝ) (Q : Matrix n r ℝ)
    (hf : Fᵀ = F) (hQ : Qᵀ*Q = 1)
    (hs : ∀ j, ∃ v, Q *ᵥ v = ((1-F)*T).col j) :
    let E := 1-F
    let P := Q*Qᵀ
    let Y := E*T
    let D := Qᵀ*Y
    let C := Qᵀ*E*Q
    Y = Q*D ∧
    (∀ A : Matrix k k ℝ, (1-P)*T*(1-A) = (1-P)*(F*T-T*A)) ∧
    Tᵀ*E^2*T = Dᵀ*D ∧ Tᵀ*E^3*T = Dᵀ*C*D ∧
    Tᵀ*E^4*T - Dᵀ*C^2*D = ((1-P)*E*Y)ᵀ*((1-P)*E*Y) ∧
    (Tᵀ*E^4*T - Dᵀ*C^2*D).PosSemidef := by
  intro E P Y D C
  have hE : Eᵀ = E := by unfold E;rw [transpose_sub,transpose_one,hf]
  have hY : P*Y = Y := by
    ext i j
    obtain ⟨v,hv⟩ := hs j
    change (P *ᵥ (Y.col j)) i = Y.col j i
    change Q *ᵥ v = Y.col j at hv
    rw [← hv,show P = Q*Qᵀ from rfl,← mulVec_mulVec,mulVec_mulVec _ Qᵀ Q,hQ,one_mulVec]
  have hy : Y = Q*D := by unfold D;rw [← Matrix.mul_assoc];exact hY.symm
  have hm := Moments.moments23 E T Q D hE hQ hy
  have hU : Pᵀ=P := by simp [P]
  have hP : P*P=P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hQ,Matrix.one_mul]
  have hc : Cᵀ = C := by simp only [C,transpose_mul,transpose_transpose,hE,Matrix.mul_assoc]
  have he : ((1-P)*E*Y)ᵀ*((1-P)*E*Y) = (E*Y)ᵀ*(E*Y)-(Qᵀ*E*Y)ᵀ*(Qᵀ*E*Y) := by
    have hh : (1-P)ᵀ*(1-P) = 1-P := by
      rw [transpose_sub,transpose_one,hU,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
        Matrix.mul_one,hP,sub_self,sub_zero]
    rw [Matrix.mul_assoc (1-P),transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (1-P)ᵀ,hh,
      Matrix.sub_mul 1 P (E*Y),Matrix.one_mul,Matrix.mul_sub]
    simp only [P,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have h4 : Tᵀ*E^4*T-Dᵀ*C^2*D = ((1-P)*E*Y)ᵀ*((1-P)*E*Y) := by
    have hcd : Qᵀ * E * Y = C*D := by rw [hy];simp only [C,Matrix.mul_assoc]
    rw [he,hcd,transpose_mul C D,hc]
    rw [show E^4 = E*E*(E*E) by rw [show (4:ℕ) = 2+2 from rfl,pow_add,pow_two],sq]
    simp only [Y,transpose_mul,hE,Matrix.mul_assoc]
  refine ⟨hy,fun A => ?_,?_,?_,h4,?_⟩
  · have h := Transport.missed P F T Y (F*T-T*A) A
      (by unfold Y E;rw [Matrix.sub_mul,Matrix.one_mul]) rfl hY
    simpa only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,
      sub_sub_sub_comm] using h
  · simpa only [pow_two,Matrix.mul_assoc] using hm.1
  · simpa only [pow_succ,pow_zero,Matrix.one_mul,C,Matrix.mul_assoc] using hm.2
  · rw [h4]
    rw [← conjTranspose_eq_transpose_of_trivial ((1-P)*E*Y)]
    exact posSemidef_conjTranspose_mul_self _
end OSG.Modes
