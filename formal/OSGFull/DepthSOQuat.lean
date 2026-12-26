import OSGFull.DepthPose
import OSGFull.QuatMap
open Matrix ObsGeom
noncomputable section
namespace OSG.DepthRing

abbrev Mat3 (B : Type) := Matrix (Fin 3) (Fin 3) B
abbrev Spin (B : Type) := Fin 4 → B
variable {B : Type} [CommRing B]

def sq (q : Spin B) := q 0^2+q 1^2+q 2^2+q 3^2
def form (q : Spin B) : Mat3 B :=
  !![q 0^2 + q 1^2 - q 2^2 - q 3^2, 2*(q 1*q 2 - q 0*q 3), 2*(q 1*q 3 + q 0*q 2);
    2*(q 1*q 2 + q 0*q 3), q 0^2 - q 1^2 + q 2^2 - q 3^2, 2*(q 2*q 3 - q 0*q 1);
    2*(q 1*q 3 - q 0*q 2), 2*(q 2*q 3 + q 0*q 1),q 0^2 - q 1^2 - q 2^2 + q 3^2]

theorem form_real (q : Spin ℝ) : ∃ R : M3, Proper R ∧ form q = sq q • R := by
  by_cases h : q=0
  · refine ⟨1,by simp [Proper],?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h,form,sq]
  have hs : sq q = Packing.normSq q := by
    simp [sq,Packing.normSq,Fin.sum_univ_succ]
    ring
  have hn : 0 < Packing.normSq q := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    intro he
    apply h
    funext i
    have h₁ : q i^2 ≤ Packing.normSq q :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    unfold Packing.normSq at h₁;rw [← he] at h₁
    exact (sq_eq_zero_iff.mp (le_antisymm h₁ (sq_nonneg _)))
  obtain ⟨v,hv,he⟩ := Quat.normalize q hn
  exact ⟨Quat.rotation v,Quat.proper v hv,hs.symm ▸ he⟩

def pivot (R : Mat3 B) := 1+R 0 0+R 1 1+R 2 2
def spin (R : Mat3 B) : Spin B :=
  ![pivot R,R 2 1-R 1 2,R 0 2-R 2 0,R 1 0-R 0 1]

/- No field assumptions. Orthogonality and the cofactor identity suffice
for the homogeneous quaternion formulas, even over nonreduced rings. -/
set_option maxHeartbeats 3500000 in
theorem spin_identity (R : Mat3 B) (ho : Rᵀ*R=1) (hd : R.det=1) :
    sq (spin R) = 4*pivot R ∧ form (spin R) = (4*pivot R) • R := by
  have ha := Matrix.mul_eq_one_comm.mp ho
  have hc : R.adjugate = Rᵀ := by
    calc
      _ = (Rᵀ*R) * R.adjugate := by rw [ho,Matrix.one_mul]
      _ = Rᵀ := by rw [Matrix.mul_assoc,mul_adjugate,hd,one_smul,Matrix.mul_one]
  rw [adjugate_fin_three] at hc
  have a00 := congrArg (fun M : Mat3 B => M 0 0) ho
  have a01 := congrArg (fun M : Mat3 B => M 0 1) ho
  have a02 := congrArg (fun M : Mat3 B => M 0 2) ho
  have a11 := congrArg (fun M : Mat3 B => M 1 1) ho
  have a12 := congrArg (fun M : Mat3 B => M 1 2) ho
  have a22 := congrArg (fun M : Mat3 B => M 2 2) ho
  have b00 := congrArg (fun M : Mat3 B => M 0 0) ha
  have b01 := congrArg (fun M : Mat3 B => M 0 1) ha
  have b02 := congrArg (fun M : Mat3 B => M 0 2) ha
  have b11 := congrArg (fun M : Mat3 B => M 1 1) ha
  have b12 := congrArg (fun M : Mat3 B => M 1 2) ha
  have b22 := congrArg (fun M : Mat3 B => M 2 2) ha
  have c00 := congrArg (fun M : Mat3 B => M 0 0) hc
  have c01 := congrArg (fun M : Mat3 B => M 0 1) hc
  have c02 := congrArg (fun M : Mat3 B => M 0 2) hc
  have c10 := congrArg (fun M : Mat3 B => M 1 0) hc
  have c11 := congrArg (fun M : Mat3 B => M 1 1) hc
  have c12 := congrArg (fun M : Mat3 B => M 1 2) hc
  have c20 := congrArg (fun M : Mat3 B => M 2 0) hc
  have c21 := congrArg (fun M : Mat3 B => M 2 1) hc
  have c22 := congrArg (fun M : Mat3 B => M 2 2) hc
  simp [Matrix.mul_apply,Fin.sum_univ_succ] at a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22
  simp at c00 c01 c02 c10 c11 c12 c20 c21 c22
  constructor
  · simp [sq,spin,pivot]
    linear_combination a00 + a11 + a22 + 2*c00 + 2*c11 + 2*c22
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form,spin,pivot]
  · linear_combination -a00 + a11 + a22 - 2*b00 + 2*c00 - 2*c11 - 2*c22
  · linear_combination -2*a01 - 2*b01 + 2*c01 + 2*c10
  · linear_combination -2*a02 - 2*b02 + 2*c02 + 2*c20
  · linear_combination -2*a01 - 2*b01 + 2*c01 + 2*c10
  · linear_combination a00 - a11 + a22 - 2*b11 - 2*c00 + 2*c11 - 2*c22
  · linear_combination -2*a12 - 2*b12 + 2*c12 + 2*c21
  · linear_combination -2*a02 - 2*b02 + 2*c02 + 2*c20
  · linear_combination -2*a12 - 2*b12 + 2*c12 + 2*c21
  · linear_combination a00 + a11 - a22 - 2*b22 - 2*c00 - 2*c11 + 2*c22

end OSG.DepthRing
