import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OSG.Certificate
open Matrix Finset
variable {n m : Type} [Fintype n] [DecidableEq n]
def charge (x : ℝ) := x - 1 - Real.log x
def defect (F : Matrix n n ℝ) : ℝ :=
  F.trace - (Fintype.card n : ℝ) - Real.log F.det

theorem spectral_sum (F : Matrix n n ℝ) (h : F.PosDef) :
    defect F = ∑ i, charge (h.isHermitian.eigenvalues i) := by
  rw [defect,h.isHermitian.trace_eq_sum_eigenvalues,h.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, charge, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Real.log_prod (fun i _ => (h.eigenvalues_pos i).ne')]

theorem pair_det [Fintype m] [DecidableEq m] (K : Matrix m n ℝ) :
    (fromBlocks 1 Kᵀ K 1).det = (1 - K * Kᵀ).det :=
  det_fromBlocks_one₁₁ Kᵀ K 1

omit [DecidableEq n] in
theorem nonnegative (x : n → ℝ) (h : ∀ i, 0 < x i) :
    0 ≤ ∑ i, charge (x i) :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (h i))

/-- Endpoint price, valid even when the extreme indices coincide. -/
theorem endpoint (x : n → ℝ) (h : ∀ i, 0 < x i) (i j : n) :
    Real.exp (-(∑ l, charge (x l))) * (x i + x j)^2 ≤ 4 * x i * x j := by
  by_cases he : i = j
  · subst j
    have hu : Real.exp (-(∑ l, charge (x l))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonnegative x h))
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (x i + x i))]
  have hs : charge (x i) + charge (x j) ≤ ∑ l, charge (x l) := by
    rw [← Finset.sum_pair (f := fun l => charge (x l)) he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (h l)))
  have hp : 0 < (x i + x j)/2 := half_pos (add_pos (h i) (h j))
  have hl := Real.log_le_sub_one_of_pos hp
  have hd : 0 < x i * x j := mul_pos (h i) (h j)
  have hh : Real.exp (-(∑ l, charge (x l))) ≤ (x i * x j)/(((x i+x j)/2)^2) := by
    rw [← Real.exp_log (div_pos hd (pow_pos hp 2)),Real.exp_le_exp,
      Real.log_div hd.ne' (pow_pos hp 2).ne', Real.log_mul (h i).ne' (h j).ne',Real.log_pow]
    unfold charge at *
    norm_num at hs ⊢
    linarith
  have hw := (le_div_iff₀ (pow_pos hp 2)).mp hh
  linarith

omit [DecidableEq n] in
/-- A discrete spectral measure of unit mass. -/
theorem moment_bound (x w : n → ℝ) (a b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (lo : ∀ i, a ≤ x i) (hi : ∀ i, x i ≤ b) :
    (∑ i, w i * x i^2) ≤ (a+b)*(∑ i, w i * x i) - a*b := by
  have e : ∑ i, w i * x i^2 ≤ ∑ i, ((a+b)*(w i*x i) - a*b*w i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith only [mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (lo i))
      (sub_nonneg.mpr (hi i)))]
  rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one] at e

/-- The exact scalar line gain as a fraction of the uncorrected energy. -/
theorem one_step (x w : n → ℝ) (i j : n) (h : ∀ l, 0 < x l)
    (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (lo : ∀ l, x i ≤ x l) (hi : ∀ l, x l ≤ x j)
    (hp : 0 < ∑ l, w l * x l^2) :
    Real.exp (-(∑ l, charge (x l))) ≤ (∑ l, w l * x l)^2 / (∑ l, w l * x l^2) := by
  have e := endpoint x h i j
  have f := moment_bound x w (x i) (x j) hw hs lo hi
  rw [le_div_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_right e hp.le
  have h₂ := mul_le_mul_of_nonneg_left f (show 0 ≤ 4*x i*x j by
    exact (mul_pos (mul_pos (by norm_num) (h i)) (h j)).le)
  apply le_of_mul_le_mul_right _ (pow_pos (add_pos (h i) (h j)) 2)
  nlinarith only [h₁,h₂,sq_nonneg ((x i+x j)*(∑ l, w l*x l)-2*x i*x j)]

theorem matrix_certificate (F : Matrix n n ℝ) (h : F.PosDef)
    (w : n → ℝ) (i j : n)
    (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l = 1)
    (lo : ∀ l, h.isHermitian.eigenvalues i ≤ h.isHermitian.eigenvalues l)
    (hi : ∀ l, h.isHermitian.eigenvalues l ≤ h.isHermitian.eigenvalues j)
    (hp : 0 < ∑ l, w l * (h.isHermitian.eigenvalues l)^2) :
    Real.exp (-defect F) ≤ (∑ l, w l * h.isHermitian.eigenvalues l)^2 /
      (∑ l, w l * (h.isHermitian.eigenvalues l)^2) := by
  rw [spectral_sum F h]
  exact one_step _ _ i j h.eigenvalues_pos hw hs lo hi hp
/-- The spectral fraction in the actual residual vector, without any
assumption about its distribution in an eigenbasis. -/
theorem vector_certificate [Nonempty n] (F : Matrix n n ℝ) (h : F.PosDef)
    (r : n → ℝ) (hr : r ≠ 0) :
    Real.exp (-defect F) ≤ (r ⬝ᵥ F *ᵥ r)^2 / ((r ⬝ᵥ r) * ((F *ᵥ r) ⬝ᵥ F *ᵥ r)) := by
  let U : Matrix n n ℝ := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have ho : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have hd : Uᵀ * F * U = diagonal x := by
    simpa only [U,x,Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hu (a b : n → ℝ) : (Uᵀ *ᵥ a) ⬝ᵥ Uᵀ *ᵥ b = a ⬝ᵥ b := by
    rw [mulVec_transpose U a,← dotProduct_mulVec,mulVec_mulVec,ho,one_mulVec]
  let v := Uᵀ *ᵥ r
  have he : Uᵀ *ᵥ (F *ᵥ r) = (diagonal x) *ᵥ v := by
    unfold v
    rw [← hd, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ U, ho, Matrix.mul_one]
  have self (v : n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    · exact Ne.symm (mt dotProduct_self_eq_zero.mp hv)
  have ha := self r hr
  have hf : F *ᵥ r ≠ 0 := by
    intro ef
    have hv := h.dotProduct_mulVec_pos hr
    rw [ef, dotProduct_zero] at hv
    exact (lt_irrefl _ hv)
  have hb := self _ hf
  let w := fun i => (v i)^2/(r ⬝ᵥ r)
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (sq_nonneg _) ha.le
  have hs : ∑ i, w i = 1 := by
    unfold w v
    simp only [sq, ← Finset.sum_div]
    change ((Uᵀ *ᵥ r) ⬝ᵥ Uᵀ *ᵥ r) / _ = _
    rw [hu,div_self ha.ne']
  have h₁ : (∑ i, w i*x i) = (r ⬝ᵥ F *ᵥ r)/(r ⬝ᵥ r) := by
    rw [← hu r (F *ᵥ r), he]
    change _ = (v ⬝ᵥ diagonal x *ᵥ v) / _
    rw [dotProduct,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; unfold w; ring
  have h₂ : (∑ i, w i*x i^2) = ((F *ᵥ r) ⬝ᵥ F *ᵥ r)/(r ⬝ᵥ r) := by
    rw [← hu (F *ᵥ r) (F *ᵥ r), he, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; unfold w; ring
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hne : 0 < ∑ l, w l*x l^2 := h₂.symm ▸ div_pos hb ha
  have q := matrix_certificate F h w i j hw hs (fun l => hi l (mem_univ _))
    (fun l => hj l (mem_univ _)) hne
  change _ ≤ (∑ l, w l*x l)^2 / (∑ l, w l*x l^2) at q
  rw [h₁,h₂] at q
  exact q.trans_eq (by field_simp)

/-- R is a square root factor of S. z is the remaining exact correction,
r = R z, and e = S z. This transports the certificate back to the shared chart. -/
theorem reduced_certificate [Nonempty n] (R M : Matrix n n ℝ)
    (h : (R*M*Rᵀ).PosDef) (z r e : n → ℝ)
    (hr : r ≠ 0) (hz : R *ᵥ z = r) (he : Rᵀ *ᵥ r = e) :
    Real.exp (-defect (M*(Rᵀ*R))) ≤
      (e ⬝ᵥ M *ᵥ e)^2 / ((e ⬝ᵥ z) * ((M *ᵥ e) ⬝ᵥ (Rᵀ*R) *ᵥ (M *ᵥ e))) := by
  have hd : defect (M*(Rᵀ*R)) = defect (R*M*Rᵀ) := by
    unfold defect
    rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul]
    congr 2
    ring
  have hq (v w : n → ℝ) : (Rᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ R *ᵥ w := by
    rw [mulVec_transpose, dotProduct_mulVec]
  have hm : R *ᵥ (M *ᵥ e) = (R*M*Rᵀ) *ᵥ r := by
    rw [← mulVec_mulVec, he, mulVec_mulVec]
  have hb : (M *ᵥ e) ⬝ᵥ (Rᵀ*R) *ᵥ (M *ᵥ e) =
      (R *ᵥ (M *ᵥ e)) ⬝ᵥ (R *ᵥ (M *ᵥ e)) := by
    rw [← mulVec_mulVec, dotProduct_comm, hq]
  have hc : e ⬝ᵥ z = r ⬝ᵥ r := by rw [← he,hq,hz]
  have ha : e ⬝ᵥ M *ᵥ e = r ⬝ᵥ R *ᵥ (M *ᵥ e) := by rw [← he,hq]
  rw [hd, hb, hc, ha, hm]
  exact vector_certificate _ h r hr

/-- A not-yet-assigned orthonormal port sees the identity under P.
All previously installed orthogonal ports can stay in place. -/
theorem port_step [Fintype m] [DecidableEq m] (P F : Matrix n n ℝ)
    (Q : Matrix n m ℝ) (X C : Matrix m m ℝ)
    (hu : Qᵀ*Q=1) (hp : P*Q=Q) (hc : Qᵀ*F*Q=C)
    (hpf : (P*F).det ≠ 0) (hx : X.det ≠ 0) (hd : C.det ≠ 0) :
    defect ((P+Q*(X-1)*Qᵀ)*F) = defect (P*F) - defect C + defect (X*C) := by
  have ht : trace ((Q*(X-1)*Qᵀ)*F) = trace (X*C) - trace C := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [Matrix.mul_assoc] at hc ⊢
    rw [hc,Matrix.sub_mul,Matrix.one_mul,trace_sub]
  have hdet : ((P+Q*(X-1)*Qᵀ)*F).det = (P*F).det * X.det := by
    have he : P+Q*(X-1)*Qᵀ = P*(1+Q*((X-1)*Qᵀ)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc P Q, hp, Matrix.mul_assoc]
    rw [he, Matrix.det_mul,Matrix.det_mul, Matrix.det_one_add_mul_comm,Matrix.mul_assoc,
      hu, Matrix.mul_one, show 1+(X-1)=X by abel,Matrix.det_mul]
    ring
  unfold defect
  rw [hdet,Real.log_mul hpf hx,Matrix.det_mul X C,Real.log_mul hx hd,
    Matrix.add_mul P,trace_add,ht]
  ring

/-- The price of an SPD trial block after conjugating by a square root. -/
theorem trial_nonnegative (R X : Matrix n n ℝ) (h : (R*X*Rᵀ).PosDef) :
    0 ≤ defect (X*(Rᵀ*R)) := by
  have eq : defect (X*(Rᵀ*R)) = defect (R*X*Rᵀ) := by
    unfold defect
    rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul]
    congr 2
    ring
  rw [eq,spectral_sum _ h]
  exact nonnegative _ h.eigenvalues_pos

theorem identity_charge : defect (1 : Matrix n n ℝ) = 0 := by
  simp [defect]

/-- Rescaling an inverse does not change the line of correction.
At trace n the defect is least among its positive rescalings. -/
theorem scale (F : Matrix n n ℝ) (c : ℝ) (hc : 0 < c)
    (ht : F.trace = Fintype.card n) (hf : F.det ≠ 0) :
    defect F ≤ defect (c • F) := by
  unfold defect
  rw [Matrix.trace_smul, smul_eq_mul, ht, Matrix.det_smul, Real.log_mul (pow_ne_zero _ hc.ne') hf,
    Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]

/-- Two spectral atoms give equality in both inequalities. -/
theorem sharp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b = 2) :
    let m₁ := b/2*a + a/2*b
    let m₂ := b/2*a^2 + a/2*b^2
    m₁^2/m₂ = 4*a*b/(a+b)^2 ∧
    4*a*b/(a+b)^2 = Real.exp (-(charge a + charge b)) := by
  have e : b/2*a^2 + a/2*b^2 = a*b := by
    nlinarith only [congrArg (fun z => a*b*z) hs]
  have f : -(charge a + charge b) = Real.log (a*b) := by
    rw [Real.log_mul ha.ne' hb.ne',charge,charge]
    linarith
  dsimp only
  rw [e,f,Real.exp_log (mul_pos ha hb),hs]
  constructor
  · field_simp
    ring
  · ring
end OSG.Certificate

