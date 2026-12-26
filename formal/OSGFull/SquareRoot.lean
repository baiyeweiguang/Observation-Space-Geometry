import OSGFull.Fraction
noncomputable section
open Matrix OSG.Flow
namespace OSG.Dual
variable {n : Type} [Fintype n] [DecidableEq n]
theorem root (K : Matrix n n ℝ) (hp : K.PosDef) :
    ∃ R : Matrix n n ℝ, R.PosDef ∧ Rᵀ = R ∧ R * R = K := by
  let h := hp.isHermitian
  let U : Matrix n n ℝ := h.eigenvectorUnitary
  let a := h.eigenvalues
  let D := diagonal (fun i => Real.sqrt (a i))
  have ho : U * Uᵀ = 1 := by
    simpa only [U,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hdiag : Uᵀ * K * U = diagonal a := by
    simpa only [U,a,Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using h.conjStarAlgAut_star_eigenvectorUnitary
  have hd : D.PosDef := Matrix.PosDef.diagonal fun i => Real.sqrt_pos.mpr (hp.eigenvalues_pos i)
  have hs : D * D = diagonal a := by
    rw [show D = diagonal _ from rfl,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hp.eigenvalues_pos i).le)
  have hu : IsUnit U := by
    apply (isUnit_iff_isUnit_det _).mpr
    have hdU := congrArg Matrix.det ho
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hdU
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    rw [hzero,zero_mul] at hdU
    exact zero_ne_one hdU
  have he := filtered_positive U D hd hu
  refine ⟨_,he,by simpa using he.isHermitian.eq,?_⟩
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*D) Uᵀ U,
    Matrix.mul_eq_one_comm.mp ho,Matrix.mul_one,Matrix.mul_assoc U D D,hs,← hdiag]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ho,Matrix.one_mul,Matrix.mul_assoc,ho,Matrix.mul_one]

theorem norm_formula (K R : Matrix n n ℝ) (hp : R.PosDef) (ht : Rᵀ = R)
    (hs : R*R = K) (l g : X n) :
    let y := R *ᵥ l - R⁻¹ *ᵥ g
    y ⬝ᵥ y = l ⬝ᵥ K *ᵥ l - 2 * (l ⬝ᵥ g) + g ⬝ᵥ K⁻¹ *ᵥ g := by
  have h1 : (R *ᵥ l) ⬝ᵥ R *ᵥ l = l ⬝ᵥ K *ᵥ l := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht,mulVec_mulVec,hs,dotProduct_comm]
  have h2 : (R⁻¹ *ᵥ g) ⬝ᵥ R⁻¹ *ᵥ g = g ⬝ᵥ K⁻¹ *ᵥ g := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,ht,mulVec_mulVec,
      ← hs,Matrix.mul_inv_rev,dotProduct_comm]
  have h3 : (R *ᵥ l) ⬝ᵥ R⁻¹ *ᵥ g = l ⬝ᵥ g := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,ht,invert_times R hp.isUnit]
  dsimp only
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,h1,h2,h3,dotProduct_comm _ (R *ᵥ l),h3]
  ring
end OSG.Dual
