import OSGFull.Joined
import OSGPath.Condition
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

def improve (S M : Matrix n n ℝ) (h w : X n) :=
  w + beta S M (h - S *ᵥ w) • (M *ᵥ (h - S *ᵥ w))

theorem invert_times (S : Matrix n n ℝ) (hs : IsUnit S) (e : X n) :
    S⁻¹ *ᵥ S *ᵥ e = e := by
  rw [mulVec_mulVec,nonsing_inv_mul S ((isUnit_iff_isUnit_det _).mp hs),one_mulVec]

theorem filtered_positive (R M : Matrix n n ℝ) (hm : M.PosDef) (hr : IsUnit R) :
    (R*M*Rᵀ).PosDef := by
  have hi : Function.Injective (fun v => v ᵥ* R) := by
    simpa only [mulVec_transpose] using
      (show Function.Injective (fun v => Rᵀ *ᵥ v) from
        Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
          (by rw [Matrix.det_transpose];exact (Matrix.isUnit_iff_isUnit_det _).mp hr)))
  simpa using hm.mul_mul_conjTranspose_same (B := R) hi

theorem sharp_fraction [Nonempty n] (S M R : Matrix n n ℝ) (h q w : X n)
    (hs : S.PosDef) (hm : M.PosDef) (hr : IsUnit R) (hf : Rᵀ * R = S)
    (hq : S *ᵥ q = h) (he : h - S *ᵥ w ≠ 0) :
    let e := h - S *ᵥ w
    let G := gap S q w
    let g := Query.score S h (improve S M h w) - Query.score S h w
    let x := (filtered_positive R M hm hr).isHermitian.eigenvalues
    G = e ⬝ᵥ S⁻¹ *ᵥ e ∧ 0 < G ∧
    g / G = (e ⬝ᵥ M *ᵥ e)^2 / (((M *ᵥ e) ⬝ᵥ S *ᵥ M *ᵥ e) * (e ⬝ᵥ S⁻¹ *ᵥ e)) ∧
    ∃ i j, (∀ l, x i ≤ x l) ∧ (∀ l, x l ≤ x j) ∧
      Real.exp (-Certificate.defect (M*S)) ≤ 4*(x j/x i)/(1+x j/x i)^2 ∧
      4*(x j/x i)/(1+x j/x i)^2 ≤ g / G := by
  let z := q-w
  let e := h - S *ᵥ w
  let r := R *ᵥ z
  let F := R*M*Rᵀ
  have hF := filtered_positive R M hm hr
  have hsz : S *ᵥ z = e := by rw [show z = q-w from rfl,mulVec_sub,hq]
  have hn : z ≠ 0 := by intro hz; apply he; change e = 0; rw [← hsz,hz,mulVec_zero]
  have hnR : r ≠ 0 := fun eq => hn (Matrix.mulVec_injective_of_isUnit hr
    (eq.trans (mulVec_zero _).symm))
  have hM : M *ᵥ e ≠ 0 := fun eq => he (Matrix.mulVec_injective_of_isUnit hm.isUnit
    (eq.trans (mulVec_zero _).symm))
  have hRt : Rᵀ *ᵥ r = e := by unfold r; rw [mulVec_mulVec,hf,hsz]
  have hi : S⁻¹ *ᵥ e = z := by rw [← hsz,invert_times _ hs.isUnit]
  have hu : gap S q w = e ⬝ᵥ S⁻¹ *ᵥ e := by
    change z ⬝ᵥ S *ᵥ z = _
    rw [hsz,hi,dotProduct_comm]
  have hpair (v w : n → ℝ) : (Rᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ R *ᵥ w := by
    rw [mulVec_transpose, dotProduct_mulVec]
  have hm' : R *ᵥ (M *ᵥ e) = F *ᵥ r := by
    unfold F
    rw [← mulVec_mulVec,hRt,mulVec_mulVec]
  have ha : e ⬝ᵥ M *ᵥ e = r ⬝ᵥ F *ᵥ r := by rw [← hm',← hpair,hRt]
  have hb : (M *ᵥ e) ⬝ᵥ S *ᵥ M *ᵥ e = (F *ᵥ r) ⬝ᵥ F *ᵥ r := by
    rw [← hm',← hf,← mulVec_mulVec,dotProduct_comm,hpair]
  have hc : e ⬝ᵥ S⁻¹ *ᵥ e = r ⬝ᵥ r := by rw [hi,← hRt,hpair]
  have hd : Certificate.defect (M*S) = Certificate.defect F := by
    unfold Certificate.defect F
    rw [← hf,← Matrix.mul_assoc,trace_mul_cycle,det_mul,det_mul,det_mul,det_mul]
    congr 2
    ring
  have hval := (Query.best_line S h w (M *ᵥ e) hs hM 0).1
  change Query.score S h (improve S M h w) - Query.score S h w =
    (M *ᵥ e ⬝ᵥ e)^2 / _ at hval
  rw [dotProduct_comm (M *ᵥ e) e] at hval
  have ht := optimize S M R h q w hs hm hr hf hq he
  refine ⟨hu,ht.2.1,?_,?_⟩
  · rw [hval,hu]; unfold e; ring
  obtain ⟨i,j,hx,hy,hl,hh⟩ := Certificate.conditioned _ hF r hnR
  refine ⟨i,j,hx,hy,?_,?_⟩
  · rwa [hd,← Certificate.kappa _ _ (hF.eigenvalues_pos i) (hF.eigenvalues_pos j)]
  · rw [← Certificate.kappa _ _ (hF.eigenvalues_pos i) (hF.eigenvalues_pos j),hval,hu,ha,hb,hc]
    exact hh.trans_eq (by ring)
end OSG.Flow
