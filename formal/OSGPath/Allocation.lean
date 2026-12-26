import OSGPath.EndToEnd
noncomputable section
open Matrix Finset
namespace OSG.Certificate
variable {n : Type} [Fintype n] [DecidableEq n]

theorem gram (A : Matrix n n ℝ) (ha : A.PosDef) :
    ∃ R : Matrix n n ℝ, IsUnit R ∧ Rᵀ * R = A := by
  let σ := ha.isHermitian.eigenvalues
  let U := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) ha.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => Real.sqrt (σ i))
  have hstar : star D = D := by simp [D,Matrix.star_eq_conjTranspose]
  have hr : (U D)ᵀ = U D := by
    have h := map_star U D
    rw [hstar] at h
    simpa [Matrix.star_eq_conjTranspose] using h.symm
  have he : D * D = diagonal (RCLike.ofReal ∘ σ : n → ℝ) := by
    rw [show D = diagonal (fun i => Real.sqrt (σ i)) from rfl,diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (show 0 ≤ σ i from (ha.eigenvalues_pos i).le)]
  have h : (U D)ᵀ * U D = A := by
    rw [hr,← map_mul,he]
    exact ha.isHermitian.spectral_theorem.symm
  refine ⟨U D,?_,h⟩
  apply (isUnit_iff_isUnit_det _).mpr
  have e := (isUnit_iff_isUnit_det A).mp ha.isUnit
  rw [← h,det_mul] at e
  exact isUnit_of_mul_isUnit_right e

theorem zero_defect (F : Matrix n n ℝ) (h : F.PosDef) :
    0 ≤ defect F ∧ (defect F = 0 ↔ F = 1) := by
  refine ⟨by rw [spectral_sum _ h]; exact nonnegative _ h.eigenvalues_pos,?_,?_⟩
  · intro e
    rw [spectral_sum _ h] at e
    have he := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (h.eigenvalues_pos i)))).mp e
    have hu : (RCLike.ofReal ∘ h.isHermitian.eigenvalues : n → ℝ) = fun _ => 1 := by
      funext i
      simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq]
      by_contra hn
      exact (sub_pos.mpr (Real.log_lt_sub_one_of_pos (h.eigenvalues_pos i) hn)).ne' (he i (mem_univ i))
    calc
      F = _ := h.isHermitian.spectral_theorem
      _ = 1 := by rw [hu,diagonal_one,map_one]
  · rintro rfl
    exact identity_charge

theorem price (C X : Matrix n n ℝ) (hc : C.PosDef) (hx : X.PosDef) :
    0 ≤ defect (X*C) ∧ (defect (X*C) = 0 ↔ X = C⁻¹) := by
  obtain ⟨R,hr,h⟩ := gram C hc
  have hi : Function.Injective (fun v => v ᵥ* R) := by
    simpa only [mulVec_transpose] using
      (show Function.Injective (fun v => Rᵀ *ᵥ v) from
        Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
          (by rw [Matrix.det_transpose];exact (Matrix.isUnit_iff_isUnit_det _).mp hr)))
  have hF : (R*X*Rᵀ).PosDef := by simpa using hx.mul_mul_conjTranspose_same (B := R) hi
  have hd : defect (X*C) = defect (R*X*Rᵀ) := by
    unfold defect
    rw [← h,← Matrix.mul_assoc,trace_mul_cycle,det_mul,det_mul,det_mul,det_mul]
    congr 2
    ring
  rw [hd,(zero_defect _ hF).2]
  refine ⟨(zero_defect _ hF).1,?_⟩
  rw [← hr.mul_left_inj,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_assoc]
  have e : R * (X*C) = R ↔ X*C = 1 := by
    conv_lhs => rhs; rw [← Matrix.mul_one R]
    exact hr.mul_right_inj
  rw [e]
  rw [← hc.isUnit.mul_left_inj (b := X) (c := C⁻¹),nonsing_inv_mul _ ((isUnit_iff_isUnit_det C).mp hc.isUnit)]

variable {ι : Type} {k : ι → Type} [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
def alloc (U : ∀ i, Matrix n (k i) ℝ) (X : ∀ i, Matrix (k i) (k i) ℝ) (s : Finset ι) :=
  1 + ∑ i ∈ s, U i * (X i - 1) * (U i)ᵀ

theorem total (F : Matrix n n ℝ) (U : ∀ i, Matrix n (k i) ℝ)
    (X C : ∀ i, Matrix (k i) (k i) ℝ) (s : Finset ι)
    (hf : F.PosDef) (hu : ∀ i, (U i)ᵀ * U i = 1)
    (ho : ∀ i j, i ≠ j → (U i)ᵀ * U j = 0)
    (hc : ∀ i, (U i)ᵀ * F * U i = C i)
    (hp : ∀ i, (C i).PosDef) (hx : ∀ i, (X i).PosDef) :
    (alloc U X s * F).det ≠ 0 ∧
    defect (alloc U X s * F) =
      defect F + ∑ i ∈ s, (defect (X i * C i) - defect (C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alloc,hf.det_pos.ne']
  | @insert i s hi ih =>
    let P := alloc U X s
    have he : P * U i = U i := by
      unfold P alloc
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.sum_mul]
      have e : (∑ j ∈ s, U j * (X j - 1) * (U j)ᵀ * U i) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Matrix.mul_assoc,ho j i (by rintro rfl;exact hi hj),Matrix.mul_zero]
      rw [e,add_zero]
    have ea : alloc U X (insert i s) = P + U i * (X i - 1) * (U i)ᵀ := by
      unfold P alloc
      rw [Finset.sum_insert hi]
      abel
    rw [ea]
    constructor
    · have ep : P + U i * (X i - 1) * (U i)ᵀ = P*(1+U i*((X i-1)*(U i)ᵀ)) := by
        rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc P (U i),he,Matrix.mul_assoc]
      have hdet : (P*F).det ≠ 0 := ih.1
      rw [ep,det_mul,det_mul,det_one_add_mul_comm,Matrix.mul_assoc,hu,Matrix.mul_one,
        show 1+(X i-1)=X i by abel]
      rw [det_mul] at hdet
      exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hdet) (hx i).det_pos.ne') hf.det_pos.ne'
    · rw [port_step P F (U i) (X i) (C i) (hu i) he (hc i) ih.1 (hx i).det_pos.ne'
        (hp i).det_pos.ne',sum_insert hi]
      change defect (alloc U X s*F) - _ + _ = _
      rw [ih.2]
      ring

theorem best (F : Matrix n n ℝ) (U : ∀ i, Matrix n (k i) ℝ)
    (X C : ∀ i, Matrix (k i) (k i) ℝ) (s : Finset ι)
    (hf : F.PosDef) (hu : ∀ i, (U i)ᵀ * U i = 1)
    (ho : ∀ i j, i ≠ j → (U i)ᵀ * U j = 0)
    (hc : ∀ i, (U i)ᵀ * F * U i = C i)
    (hp : ∀ i, (C i).PosDef) (hx : ∀ i, (X i).PosDef) :
    let opt := alloc U (fun i => (C i)⁻¹) s
    defect F - defect (opt * F) = ∑ i ∈ s, defect (C i) ∧
    defect (opt * F) ≤ defect (alloc U X s * F) ∧
    (defect (opt * F) = defect (alloc U X s * F) ↔ ∀ i ∈ s, X i = (C i)⁻¹) := by
  have he := (total F U (fun i => (C i)⁻¹) C s hf hu ho hc hp (fun i => (hp i).inv)).2
  have hh (i : ι) : (C i)⁻¹ * C i = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hp i).isUnit)
  simp only [hh,identity_charge,zero_sub,Finset.sum_neg_distrib] at he
  have h := (total F U X C s hf hu ho hc hp hx).2
  rw [Finset.sum_sub_distrib] at h
  dsimp only
  rw [he,h]
  have hnn (i : ι) (_hi : i ∈ s) := (price (C i) (X i) (hp i) (hx i)).1
  refine ⟨by ring,by linarith [Finset.sum_nonneg hnn],?_⟩
  have e : (∑ i ∈ s, defect (X i * C i)) = 0 ↔ ∀ i ∈ s, X i = (C i)⁻¹ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
    exact forall_congr' fun i => forall_congr' fun _ => (price (C i) (X i) (hp i) (hx i)).2
  rw [← e]
  constructor <;> intro h' <;> linarith

theorem pair_price {m : Type} [Fintype m] [DecidableEq m] (K : Matrix m n ℝ) :
    defect (fromBlocks 1 Kᵀ K 1) = -Real.log (1 - K*Kᵀ).det := by
  have ht : (fromBlocks 1 Kᵀ K 1).trace = (Fintype.card (n ⊕ m) : ℝ) := by
    simp [trace, Fintype.sum_sum_type]
  rw [defect,ht,pair_det,sub_self,zero_sub]

theorem paired_optimum {α β : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (F : Matrix n n ℝ) (s : Finset ι)
    (U : ∀ i, Matrix n (α i ⊕ β i) ℝ) (K : ∀ i, Matrix (β i) (α i) ℝ)
    (X : ∀ i, Matrix (α i ⊕ β i) (α i ⊕ β i) ℝ)
    (hf : F.PosDef) (hu : ∀ i, (U i)ᵀ * U i = 1)
    (ho : ∀ i j, i ≠ j → (U i)ᵀ * U j = 0)
    (hc : ∀ i, (U i)ᵀ * F * U i = fromBlocks 1 (K i)ᵀ (K i) 1)
    (hx : ∀ i, (X i).PosDef) :
    let C := fun i => (U i)ᵀ * F * U i
    let opt := alloc U (fun i => (C i)⁻¹) s
    (∀ i, ((C i)⁻¹).PosDef) ∧
    defect F - defect (opt * F) = ∑ i ∈ s, -Real.log (1 - K i*(K i)ᵀ).det ∧
    defect (opt * F) ≤ defect (alloc U X s * F) ∧
    (defect (opt * F) = defect (alloc U X s * F) ↔ ∀ i ∈ s, X i = (C i)⁻¹) := by
  let C := fun i => (U i)ᵀ * F * U i
  have hp (i : ι) : (C i).PosDef := by
    have hi : Function.Injective (U i).mulVec := by
      intro v w he
      have e := congrArg ((U i)ᵀ).mulVec he
      simpa only [mulVec_mulVec,hu,one_mulVec] using e
    simpa [C] using hf.conjTranspose_mul_mul_same hi
  have h := best F U X C s hf hu ho (fun _ => rfl) hp hx
  refine ⟨fun i => (hp i).inv,h.1.trans ?_,h.2⟩
  exact Finset.sum_congr rfl fun i _ => by rw [show C i = _ from hc i, pair_price]
end OSG.Certificate
