import OSGFull.Stereo
import OSGFull.Arc
open Matrix ObsGeom Filter
open scoped Topology
noncomputable section
namespace OSG.Pose
def skew (w : V3) : M3 := !![0,-w 2,w 1; w 2,0,-w 0; -w 1,w 0,0]

theorem spin (w x : V3) : skew w *ᵥ x = w ⨯₃ x := by
  funext i
  fin_cases i <;> simp [skew,mulVec,dotProduct,Fin.sum_univ_three,crossProduct] <;> ring

theorem skew_transpose (w : V3) : (skew w)ᵀ = -skew w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem spin_transport (w : V3) (R : M3) (h : Proper R) :
    skew (R *ᵥ w) * R = R * skew w := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,spin,spin,ro_cross_transport h]

theorem spin_sub (w x : V3) : skew (w-x) = skew w-skew x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew] <;> ring

def left (w : V3) (t : ℝ) := (1:M3)-(t/2) • skew w
def rot (w : V3) (t : ℝ) := (left w t)⁻¹ * (left w t)ᵀ

theorem left_unit (w : V3) (t : ℝ) : IsUnit (left w t) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have h : (left w t).det = 1+t^2/4*((w 0)^2+(w 1)^2+(w 2)^2) := by
    simp [left,skew,Matrix.det_fin_three]
    ring
  rw [h]
  positivity

theorem rot_proper (w : V3) (t : ℝ) : Proper (rot w t) := by
  let L := left w t
  have hd := (isUnit_iff_isUnit_det _).mp (left_unit w t)
  have ht : IsUnit Lᵀ.det := by rw [det_transpose];exact hd
  have hm : L * Lᵀ = Lᵀ * L := by
    simp only [L,left,transpose_sub,transpose_one,transpose_smul,skew_transpose,smul_neg,
      sub_neg_eq_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hi : L*Lᵀ⁻¹ = Lᵀ⁻¹*L := by
    calc
      L*Lᵀ⁻¹ = Lᵀ⁻¹*(Lᵀ*L)*Lᵀ⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ ht]
      _ = _ := by rw [← hm,Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ ht,Matrix.mul_one]
  constructor
  · change (L⁻¹ * Lᵀ)ᵀ * (L⁻¹ * Lᵀ) = 1
    rw [transpose_mul,transpose_transpose,transpose_nonsing_inv,hi,Matrix.mul_assoc,← Matrix.mul_assoc L,
      mul_nonsing_inv _ hd,Matrix.one_mul,nonsing_inv_mul _ ht]
  · rw [rot,det_mul,det_transpose,← det_mul,nonsing_inv_mul _ hd,det_one]

def matRate (R : ℝ → M3) (W : M3) := ∀ i j, HasDerivAt (fun s => R s i j) (W i j) 0

theorem rot_zero (w : V3) : rot w 0 = 1 := by simp [rot,left]

theorem rot_rate (w : V3) : matRate (rot w) (skew w) := by
  let L := left w
  have he (t : ℝ) : rot w t = 1 + t • ((L t)⁻¹ * skew w) := by
    have h : (L t)ᵀ = L t + t • skew w := by
      simp only [L,left,transpose_sub,transpose_one,transpose_smul,skew_transpose]
      module
    change (L t)⁻¹ * (L t)ᵀ = _
    rw [h,Matrix.mul_add,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (left_unit _ _)),Matrix.mul_smul]
  have hl : ContinuousAt L 0 := by unfold L left;fun_prop
  have hu := (OSG.Flow.inv_cont _ (left_unit w 0)).comp (f := L) hl
  have hc : ContinuousAt (fun t => (L t)⁻¹ * skew w) 0 :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (f := fun t => ((L t)⁻¹,skew w)) (hu.prodMk continuousAt_const)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := (continuousAt_pi.mp (continuousAt_pi.mp hc i) j).continuousWithinAt
    (s := ({0}ᶜ : Set ℝ))
  have hz : L 0 = 1 := by simp [L,left]
  change Tendsto (fun t => ((L t)⁻¹ * skew w) i j) (𝓝[≠] (0:ℝ)) (𝓝 (((L 0)⁻¹ * skew w) i j)) at ht
  rw [hz,inv_one,Matrix.one_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  simp [he,hn]
end OSG.Pose
