import OSGFull.Work
open Matrix
noncomputable section
namespace OSG.Flow
variable {n : Type} [Fintype n] [DecidableEq n]

theorem pairing_transport (T : Matrix n n ℝ) (ht : IsUnit T) (a x : X n) :
    (Tᵀ *ᵥ a) ⬝ᵥ T⁻¹ *ᵥ x = a ⬝ᵥ x := by
  rw [mulVec_transpose,← dotProduct_mulVec,mulVec_mulVec,mul_nonsing_inv T
    ((isUnit_iff_isUnit_det _).mp ht),one_mulVec]

theorem transported_certificate (S M R T : Matrix n n ℝ) (ht : IsUnit T) (hr : Rᵀ*R=S)
    (h q w : X n) :
    let A := Tᵀ*S*T
    let B := T⁻¹*M*(T⁻¹)ᵀ
    let c := Tᵀ *ᵥ h
    let a := T⁻¹ *ᵥ q
    let v := T⁻¹ *ᵥ w
    let e := h - S *ᵥ w
    let r := c - A *ᵥ v
    (R*T)ᵀ*(R*T) = A ∧ (R*T)*B*(R*T)ᵀ = R*M*Rᵀ ∧
    Certificate.defect (B*A) = Certificate.defect (M*S) ∧
    r = Tᵀ *ᵥ e ∧ B *ᵥ r = T⁻¹ *ᵥ (M *ᵥ e) ∧
    beta A B r = beta S M e ∧
    Query.score A c v = Query.score S h w ∧ gap A a v = gap S q w ∧
    improve A B c v = T⁻¹ *ᵥ improve S M h w ∧
    ∀ t, gain A B c v t = gain S M h w t := by
  intro A B c a v e r
  have hti := mul_nonsing_inv T ((isUnit_iff_isUnit_det _).mp ht)
  have htt : (T⁻¹)ᵀ*Tᵀ = 1 := by rw [← transpose_mul,hti,transpose_one]
  have hh : (R*T)ᵀ*(R*T) = A := by simp only [A,transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc Tᵀ Rᵀ R,hr]
  have hf : (R*T)*B*(R*T)ᵀ = R*M*Rᵀ := by
    unfold B
    rw [transpose_mul,← Matrix.mul_assoc (R*T) (T⁻¹*M) (T⁻¹)ᵀ,
      ← Matrix.mul_assoc (R*T) T⁻¹ M, Matrix.mul_assoc R T T⁻¹,hti,Matrix.mul_one,
      Matrix.mul_assoc _ (T⁻¹)ᵀ,← Matrix.mul_assoc (T⁻¹)ᵀ,htt,Matrix.one_mul]
  have hd (U N : Matrix n n ℝ) : Certificate.defect (N*(Uᵀ*U)) =
      Certificate.defect (U*N*Uᵀ) := by
    unfold Certificate.defect
    rw [← Matrix.mul_assoc, trace_mul_cycle,det_mul,det_mul,det_mul,det_mul]
    congr 2
    ring
  have hs (x : X n) : A *ᵥ T⁻¹ *ᵥ x = Tᵀ *ᵥ S *ᵥ x := by
    unfold A
    rw [← mulVec_mulVec,mulVec_mulVec _ T T⁻¹,hti,one_mulVec,← mulVec_mulVec]
  have he : r = Tᵀ *ᵥ e := by unfold r c e v; rw [hs,mulVec_sub]
  have hp : B *ᵥ r = T⁻¹ *ᵥ (M *ᵥ e) := by
    unfold B
    rw [he,← mulVec_mulVec,mulVec_mulVec _ (T⁻¹)ᵀ Tᵀ,htt,one_mulVec,← mulVec_mulVec]
  have henergy (x : X n) : (T⁻¹ *ᵥ x) ⬝ᵥ A *ᵥ T⁻¹ *ᵥ x = x ⬝ᵥ S *ᵥ x := by
    rw [hs,dotProduct_comm,pairing_transport T ht,dotProduct_comm]
  have hbeta : beta A B r = beta S M e := by
    unfold beta
    rw [hp,henergy,he,dotProduct_comm,pairing_transport T ht,dotProduct_comm]
  have hscore (u : X n) : Query.score A c (T⁻¹ *ᵥ u) = Query.score S h u := by
    unfold Query.score c
    rw [pairing_transport T ht,henergy]
  refine ⟨hh,hf,?_,he,hp,hbeta,hscore w,?_,?_,?_⟩
  · rw [← hh,hd,hf,← hr,hd]
  · unfold gap a v
    rw [← mulVec_sub,henergy]
  · change v + beta A B r • (B *ᵥ r) = _
    rw [hbeta,hp,improve,mulVec_add,mulVec_smul]
  · intro t
    change Query.score A c (v+t • (B *ᵥ r)) - Query.score A c v = _
    rw [hp,show v = T⁻¹ *ᵥ w from rfl,← mulVec_smul,← mulVec_add,hscore,hscore]
    rfl
end OSG.Flow
