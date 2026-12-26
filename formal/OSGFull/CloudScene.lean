import OSGFull.CloudCurvature
open Matrix ObsGeom OSG.Tracks Filter
open scoped Topology
noncomputable section
namespace OSG.Cloud
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def rel (a b : Cam) := a.Rᵀ * b.R
def offset (a b : Cam) := a.C - rel a b *ᵥ b.C
def liftCam (a : Cam) (P : V3) (b : X → Cam) (Y : X → V3) (s : X) :=
  (a.C + a.Rᵀ *ᵥ atCam (b s) (Y s)) - P
def observed (B : ℝ) (b : X → Cam) (Y : X → V3) (z : V3) (s : X) :=
  camera B (atCam (b s) (Y s)) - z

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem lift_formula (a : Cam) (P : V3) (b : X → Cam) (Y : X → V3) (s : X) :
    P + liftCam a P b Y s = rel a (b s) *ᵥ Y s + offset a (b s) := by
  rw [liftCam,atCam,mulVec_mulVec,mulVec_sub,offset,rel]
  abel

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem observed_eq (B : ℝ) (a : Cam) (P z : V3) (b : X → Cam) (Y : X → V3) :
    pull B a P z (liftCam a P b Y) = observed B b Y z := by
  funext s
  have he : atCam a P + a.R *ᵥ liftCam a P b Y s = atCam (b s) (Y s) := by
    rw [atCam,← mulVec_add,liftCam,show P-a.C+(a.C+a.Rᵀ *ᵥ atCam (b s) (Y s)-P) =
      a.Rᵀ *ᵥ atCam (b s) (Y s) by abel,mulVec_mulVec,Matrix.mul_eq_one_comm.mp a.rot.1,one_mulVec]
  rw [pull,he,observed]

omit [NormedSpace ℝ X] in
theorem lift_zero (a : Cam) (P : V3) (b : X → Cam) (Y : X → V3)
    (hb : b 0 = a) (hy : Y 0 = P) : liftCam a P b Y 0 = 0 := by
  rw [liftCam,hb,hy,atCam,mulVec_mulVec,a.rot.1,one_mulVec]
  abel

theorem lift_smooth (a : Cam) (P : V3) (b : X → Cam) (Y : X → V3)
    (hr : ∀ i j, ContDiffAt ℝ 2 (fun s => (b s).R i j) 0)
    (hc : ContDiffAt ℝ 2 (fun s => (b s).C) 0) (hy : ContDiffAt ℝ 2 Y 0) :
    ContDiffAt ℝ 2 (liftCam a P b Y) 0 := by
  have hq : ContDiffAt ℝ 2 (fun s => atCam (b s) (Y s)) 0 := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [atCam,mulVec,dotProduct]
    apply ContDiffAt.sum
    intro j _
    exact (hr i j).mul (contDiffAt_pi.mp (hy.sub hc) j)
  exact (contDiffAt_const.add
    (a.Rᵀ.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hq)).sub contDiffAt_const

variable {E I : Type} {T : E → Type} [∀ e, Fintype (T e)] {P : I → V3}
def moved (a : I → Cam) (b : I → X → Cam) (P : I → V3) (Y : I → X → V3) :=
  fun i => liftCam (a i) (P i) (b i) (Y i)

def neighboring (m : ∀ e, Link I (T e) P) (a : I → Cam) (b : I → X → Cam)
    (Y : I → X → V3) (w u : E → X → V3) :=
  ∀ e j, ∀ᶠ s in 𝓝 0,
    let l := (m e).l j
    let r := (m e).r j
    let R := Pose.rot (w e s) 1
    Y r s = Y l s ∧
    rel (a r) (b r s) = R * rel (a l) (b l s) ∧
    offset (a r) (b r s) = R *ᵥ offset (a l) (b l s) + (Pose.left (w e s) 1)⁻¹ *ᵥ u e s

omit [NormedSpace ℝ X] in
theorem shared_motion (m : ∀ e, Link I (T e) P) (a : I → Cam) (b : I → X → Cam)
    (Y : I → X → V3) (w u : E → X → V3) (h : neighboring m a b Y w u) :
    compatible m (moved a b P Y) w u := by
  intro e j
  filter_upwards [h e j] with s hs
  obtain ⟨hy,hr,ht⟩ := hs
  unfold moved
  rw [lift_formula,rigidStep,lift_formula,hy,hr,ht,mulVec_add,mulVec_mulVec,add_assoc]

variable [Fintype I] [DecidableEq I] [Fintype E]
theorem scene_curvature (m : ∀ e, Link I (T e) P) (B : ℝ) (a : I → Cam) (z : I → V3)
    (b : I → X → Cam) (Y : I → X → V3) (w u : E → X → V3)
    (hb : 0 < B) (hz : ∀ i, 0 < atCam (a i) (P i) 2)
    (h : neighboring m a b Y w u)
    (hr : ∀ i j k, ContDiffAt ℝ 2 (fun s => (b i s).R j k) 0)
    (hc : ∀ i, ContDiffAt ℝ 2 (fun s => (b i s).C) 0)
    (hy : ∀ i, ContDiffAt ℝ 2 (Y i) 0)
    (hb0 : ∀ i, b i 0 = a i) (hy0 : ∀ i, Y i 0 = P i)
    (hw : ∀ e, ContDiffAt ℝ 2 (w e) 0) (hw0 : ∀ e, w e 0 = 0)
    (hu : ∀ e, ContDiffAt ℝ 2 (u e) 0) (v : X) :
    let r := fun i => observed B (b i) (Y i) (z i)
    let y := fun i => fderiv ℝ (moved a b P Y i) 0 v
    let θ := fun e => fderiv ℝ (w e) 0 v
    (∑ i, baseNormal B a m i ⬝ᵥ fderiv ℝ (fderiv ℝ (r i)) 0 v v) =
      2 * (∑ e, ∑ j, momentTerm (m e) y (θ e) j) +
      2 * (∑ i, (beta (a i) (P i) ⬝ᵥ y i) * (equilibriumForce m i ⬝ᵥ y i)) := by
  have ht := normal_curvature m B a z _ w u hb hz (shared_motion m a b Y w u h)
    (fun i => lift_smooth _ _ _ _ (hr i) (hc i) (hy i))
    (fun i => lift_zero _ _ _ _ (hb0 i) (hy0 i)) hw hw0 hu v
  simpa only [moved,observed_eq] using ht
end OSG.Cloud
