import OSGFull.LocalImmersion
import OSGFull.RelativePath
open Matrix Module OSG.Four Filter ObsGeom
open scoped Topology
noncomputable section
namespace OSG.LocalFamily
abbrev Model (A B : Type) := (Camera A → Fin 3 → V3) × (Camera A → V3) × (Point B → V3)
variable {A B : Type} [Fintype A] [Fintype B]
def R (s : Model A B) (i : Camera A) := Matrix.of (s.1 i)
def T (s : Model A B) (i : Camera A) := s.2.1 i
def P (s : Model A B) (j : Point B) := s.2.2 j
def samples (s : Model A B) : Space A B := fun e => R s e.1 *ᵥ P s e.2 + T s e.1
def fixed (s : Model A B) := R s (.inl 0) = 1 ∧ T s (.inl 0) = 0
def calibrated (s : Model A B) := ∀ i, Proper (R s i)
def basis (q : Space A B) (i : Camera A) :=
  frame (q (i,.inl 1)-q (i,.inl 0)) (q (i,.inl 2)-q (i,.inl 0))
def unit (q : Space A B) := (basis q (.inl 0)).det ≠ 0

omit [Fintype A] [Fintype B] in
theorem lift_sample {q : Space A B} (hp : valid q) (r : Row A B) (i : Fin 3) (j : Fin 4) :
    cloud (read r (picture q),crop r (logZ q)) i j = q (edgeOf r (i,j)) :=
  congrFun (recover hp) (edgeOf r (i,j))

omit [Fintype A] [Fintype B] in
theorem consistent {s : Model A B} (hc : calibrated s) (hp : valid (samples s)) (r : Row A B) :
    compatible (read r (picture (samples s)),crop r (logZ (samples s))) := by
  intro i
  let m := cameraLabel r.1 r.2 0
  let n := cameraLabel r.1 r.2 i.succ
  let U := R s n * (R s m)ᵀ
  refine ⟨U,Pose.product _ _ (hc n) (proper_transpose (hc m)),T s n - U *ᵥ T s m,fun j => ?_⟩
  rw [lift_sample hp,lift_sample hp]
  let p := P s (pointLabel r.1 r.2 j)
  change R s n *ᵥ p + T s n = U *ᵥ (R s m *ᵥ p + T s m) + (T s n - U *ᵥ T s m)
  rw [mulVec_add,mulVec_mulVec,show U * R s m = R s n by unfold U; rw [
    Matrix.mul_assoc,(hc m).1,Matrix.mul_one]]
  abel

omit [Fintype A] [Fintype B] in
theorem world_points {s : Model A B} (h : fixed s) (j : Point B) :
    samples s (.inl 0,j) = P s j := by simp [samples,h.1,h.2]

omit [Fintype A] [Fintype B] in
theorem basis_rotation {s : Model A B} (h : fixed s) (hc : calibrated s) (i : Camera A) :
    basis (samples s) i = basis (samples s) (.inl 0) * (R s i)ᵀ := by
  have he (j : Fin 4) : samples s (i,.inl j)-samples s (i,.inl 0) =
      R s i *ᵥ (P s (.inl j)-P s (.inl 0)) := by simp [samples,mulVec_sub]
  simp only [basis,world_points h,he]
  let a := P s (.inl 1)-P s (.inl 0)
  let b := P s (.inl 2)-P s (.inl 0)
  change frame (R s i *ᵥ a) (R s i *ᵥ b) = frame a b * (R s i)ᵀ
  ext j k
  change _ = (frame a b j ᵥ* (R s i)ᵀ) k
  rw [vecMul_transpose]
  fin_cases j
  · rfl
  · rfl
  · exact congrFun (ro_cross_transport (hc i) _ _) k

def restoreR (q : Space A B) (i : Camera A) := ((basis q (.inl 0))⁻¹ * basis q i)ᵀ
def restore (q : Space A B) : Model A B :=
  (fun i j k => restoreR q i j k, fun i => q (i,.inl 0) - restoreR q i *ᵥ q root,
    fun j => q (.inl 0,j))

omit [Fintype A] [Fintype B] in
theorem restore_scene {s : Model A B} (h : fixed s) (hc : calibrated s) (hu : unit (samples s)) :
    restore (samples s) = s := by
  have he (i : Camera A) : restoreR (samples s) i = R s i := by
    rw [restoreR,basis_rotation h hc i,Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr hu),transpose_transpose]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j k
    exact congrFun (congrFun (he i) j) k
  · funext i
    change samples s (i,.inl 0) - restoreR (samples s) i *ᵥ samples s (.inl 0,.inl 0) = T s i
    rw [he,world_points h]
    exact add_sub_cancel_left _ _
  · exact funext (world_points h)

theorem smooth_samples : ContDiff ℝ 1 (samples (A := A) (B := B)) := by
  refine contDiff_pi.mpr fun e => contDiff_pi.mpr fun i => ?_
  simp [samples,R,T,P,mulVec,dotProduct,Fin.sum_univ_three]
  fun_prop

theorem smooth_basis (i : Camera A) (j k : Fin 3) :
    ContDiff ℝ 1 (fun q : Space A B => basis q i j k) := by
  fin_cases j <;> fin_cases k <;> simp [basis,frame,cross_apply] <;> fun_prop

theorem smooth_det : ContDiff ℝ 1 (fun q : Space A B => (basis q (.inl 0)).det) := by
  have h := smooth_basis (A := A) (B := B) (.inl 0)
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply ContDiff.sub | apply ContDiff.add | apply ContDiff.mul

theorem smooth_inverse {q : Space A B} (hu : unit q) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun p : Space A B => ((basis p (.inl 0))⁻¹) i j) q := by
  have h := smooth_basis (A := A) (B := B) (.inl 0)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply (smooth_det.contDiffAt.inv hu).mul
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;>
    repeat' first | exact (h _ _).contDiffAt | apply ContDiffAt.sub | apply ContDiffAt.add |
      apply ContDiffAt.mul | apply ContDiffAt.neg

theorem smooth_restore {q : Space A B} (hu : unit q) : ContDiffAt ℝ 1 restore q := by
  have hi := smooth_inverse hu
  have hb := smooth_basis (A := A) (B := B)
  have hr (i : Camera A) (j k : Fin 3) :
      ContDiffAt ℝ 1 (fun p : Space A B => restoreR p i j k) q := by
    simp only [restoreR,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_three]
    repeat' first | exact hi _ _ | exact (hb _ _ _).contDiffAt | apply ContDiffAt.add | apply ContDiffAt.mul
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k => hr i j k
  apply ContDiffAt.prodMk
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    have hc (e : Edge A B) (k : Fin 3) : ContDiffAt ℝ 1 (fun p : Space A B => p e k) q := by fun_prop
    repeat' first | exact hr _ _ _ | exact hc _ _ | apply ContDiffAt.add |
      apply ContDiffAt.mul | apply ContDiffAt.sub | apply ContDiffAt.neg
  · refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k => ?_
    change ContDiffAt ℝ 1 (fun p : Space A B => p (.inl 0,j) k) q
    fun_prop
end OSG.LocalFamily
