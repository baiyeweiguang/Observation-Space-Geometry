import OSGFull.PackingSphere
import OSGFull.ShapeRank
open Matrix ObsGeom OSG.Packing
noncomputable section
namespace OSG.Quat
abbrev Q4 := Fin 4 → ℝ
def rotation (q : Q4) : M3 :=
  !![q 0^2 + q 1^2 - q 2^2 - q 3^2, 2*(q 1*q 2 - q 0*q 3), 2*(q 1*q 3 + q 0*q 2);
    2*(q 1*q 2 + q 0*q 3), q 0^2 - q 1^2 + q 2^2 - q 3^2, 2*(q 2*q 3 - q 0*q 1);
    2*(q 1*q 3 - q 0*q 2), 2*(q 2*q 3 + q 0*q 1),q 0^2 - q 1^2 - q 2^2 + q 3^2]

set_option maxHeartbeats 1200000 in
theorem proper (q : Q4) (h : normSq q = 1) : Proper (rotation q) := by
  constructor
  · have e : (rotation q)ᵀ * rotation q = (normSq q)^2 • (1:M3) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotation,Matrix.mul_apply,Fin.sum_univ_succ,normSq] <;> ring
    rw [e,h];simp
  · have e : (rotation q).det = (normSq q)^3 := by
      simp [rotation,Matrix.det_fin_three,normSq,Fin.sum_univ_succ]
      ring
    rw [e,h,one_pow]

theorem homogeneous (q : Q4) (k : ℝ) : rotation (k • q) = k^2 • rotation q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> ring

def seed (v : V3) : Q4 := ![1,v 0,v 1,v 2]
theorem seed_pos (v : V3) : 0 < normSq (seed v) := by
  simp [seed,normSq,Fin.sum_univ_succ];positivity

theorem normalize (q : Q4) (h : 0 < normSq q) :
    ∃ u : Q4, normSq u = 1 ∧ rotation q = normSq q • rotation u := by
  let k := (Real.sqrt (normSq q))⁻¹
  have hk : k^2=(normSq q)⁻¹ := by unfold k;rw [inv_pow,Real.sq_sqrt h.le]
  refine ⟨k • q,?_,?_⟩
  · have e : normSq (k • q) = k^2*normSq q := by
      simp [normSq,Finset.mul_sum,mul_pow]
    rw [e,hk,inv_mul_cancel₀ h.ne']
  · rw [homogeneous,hk,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem seed_equation (v : V3) :
    (1-Pose.skew v) * rotation (seed v) = normSq (seed v) • (1+Pose.skew v) := by
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,seed,Pose.skew,Fin.sum_univ_succ,normSq] <;> ring

theorem skew_recovery (R : M3) (h : Rᵀ*R=1) (hu : IsUnit (R+1).det) :
    ∃ v, (1-Pose.skew v)*R = 1+Pose.skew v := by
  let B := R+1
  let A := (R-1)*B⁻¹
  have he : A*B=R-1 := by
    rw [show A=(R-1)*B⁻¹ from rfl,Matrix.mul_assoc,nonsing_inv_mul B hu,Matrix.mul_one]
  have hg : Bᵀ*(Aᵀ+A)*B=0 := by
    rw [Matrix.mul_add Bᵀ Aᵀ A,Matrix.add_mul,← transpose_mul,he,Matrix.mul_assoc Bᵀ,he]
    unfold B
    simp only [transpose_sub,transpose_one,transpose_add,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,h]
    abel
  have hb : IsUnit Bᵀ.det := by rw [det_transpose];exact hu
  have hsk : Aᵀ = -A := by
    have e := congrArg (fun M => Bᵀ⁻¹*M*B⁻¹) hg
    dsimp only at e
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hb,Matrix.mul_assoc,
      mul_nonsing_inv _ hu,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at e
    exact eq_neg_of_add_eq_zero_left e
  obtain ⟨v,hv⟩ := Shape.axial A hsk
  refine ⟨v,?_⟩
  unfold B at he
  rw [Matrix.mul_add,Matrix.mul_one] at he
  rw [hv,Matrix.sub_mul,Matrix.one_mul,show A*R=R-1-A from eq_sub_of_add_eq he]
  abel

theorem in_chart (R : M3) (h : Rᵀ*R=1) (hu : IsUnit (R+1).det) :
    ∃ q : Q4, normSq q=1 ∧ rotation q=R := by
  obtain ⟨v,hv⟩ := skew_recovery R h hu
  obtain ⟨q,hq,he⟩ := normalize _ (seed_pos v)
  have h₀ := seed_equation v
  rw [he,Matrix.mul_smul,← hv] at h₀
  have h₁ := smul_right_injective _ (seed_pos v).ne' h₀
  have ha : IsUnit (1-Pose.skew v) := by simpa [Pose.left] using Pose.left_unit v 2
  exact ⟨q,hq,ha.mul_right_inj.mp h₁⟩
end OSG.Quat
