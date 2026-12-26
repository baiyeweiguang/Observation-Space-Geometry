import OSGFull.LocalDensity
open Matrix Module OSG.Four Filter ObsGeom OSG.LocalFamily
open scoped Topology ContDiff
noncomputable section
namespace OSG.Segment

variable {A B : Type}

/-- Relative rotations use the first camera as reference. No pose is locked. -/
def relativeAt (s : Model A B) (i : Camera A) := R s i * (R s (.inl 0))ᵀ

theorem intrinsic_frame (s : Model A B) (hc : calibrated s) (i : Camera A) :
    basis (samples s) i =
      frame (P s (.inl 1)-P s (.inl 0)) (P s (.inl 2)-P s (.inl 0)) * (R s i)ᵀ := by
  have he (j : Fin 4) : samples s (i,.inl j) - samples s (i,.inl 0) =
      R s i *ᵥ (P s (.inl j)-P s (.inl 0)) := by simp [samples,mulVec_sub]
  simp only [basis,he]
  let a := P s (.inl 1)-P s (.inl 0)
  let b := P s (.inl 2)-P s (.inl 0)
  ext j k
  change frame (R s i *ᵥ a) (R s i *ᵥ b) j k = (frame a b j ᵥ* (R s i)ᵀ) k
  rw [vecMul_transpose]
  fin_cases j
  · rfl
  · rfl
  · exact congrFun (ro_cross_transport (hc i) _ _) k

theorem read_relative (s : Model A B) (hc : calibrated s) (hu : unit (samples s))
    (i : Camera A) : restoreR (samples s) i = relativeAt s i := by
  have he : basis (samples s) i = basis (samples s) (.inl 0) * (relativeAt s i)ᵀ := by
    rw [intrinsic_frame s hc,intrinsic_frame s hc,relativeAt,transpose_mul,transpose_transpose,
      Matrix.mul_assoc,← Matrix.mul_assoc (R s (.inl 0))ᵀ,(hc (.inl 0)).1,Matrix.one_mul]
  rw [restoreR,he,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu),
    transpose_transpose]

def alignScale (a s : Model A B) := samples a root 2 / samples s root 2

/-- Use the first axial depth of the reference scene as a common scale. -/
def align (a s : Model A B) : Model A B :=
  (s.1,alignScale a s • s.2.1,alignScale a s • s.2.2)

theorem align_same {a : Model A B} (ha : valid (samples a)) : align a a = a := by
  simp [align,alignScale,div_self (ha root).ne']

theorem align_samples (a s : Model A B) :
    samples (align a s) = alignScale a s • samples s := by
  funext e
  change R s e.1 *ᵥ (alignScale a s • P s e.2) + alignScale a s • T s e.1 =
    alignScale a s • (R s e.1 *ᵥ P s e.2 + T s e.1)
  rw [mulVec_smul,smul_add]

theorem align_valid {a s : Model A B} (ha : valid (samples a)) (hs : valid (samples s)) :
    valid (samples (align a s)) := by
  intro e
  rw [align_samples]
  exact mul_pos (div_pos (ha root) (hs root)) (hs e)

theorem align_root (a : Model A B) {s : Model A B} (hs : valid (samples s)) :
    samples (align a s) root 2 = samples a root 2 := by
  rw [align_samples]
  exact div_mul_cancel₀ _ (hs root).ne'

theorem align_picture {a s : Model A B} (ha : valid (samples a)) (hs : valid (samples s)) :
    picture (samples (align a s)) = picture (samples s) := by
  rw [align_samples]
  funext e
  exact mul_div_mul_left _ _ (div_pos (ha root) (hs root)).ne'

variable [Fintype A] [Fintype B]

theorem align_continuous {a : Model A B} (ha : valid (samples a)) :
    ContinuousAt (align a) a := by
  have hd : ContinuousAt (fun s : Model A B => samples s root 2) a :=
    continuousAt_pi.mp (continuousAt_pi.mp smooth_samples.continuous.continuousAt root) 2
  have hk : ContinuousAt (alignScale a) a := continuousAt_const.div hd (ha root).ne'
  exact continuousAt_fst.prodMk ((hk.smul continuousAt_snd.fst).prodMk
    (hk.smul continuousAt_snd.snd))

end OSG.Segment
