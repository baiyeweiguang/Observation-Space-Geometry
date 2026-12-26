import OSGFull.RelativePath
open Matrix ObsGeom
noncomputable section
namespace OSG.Pose

def coord (s : Chain) (a : ℕ) (P : V3) := s.R a *ᵥ (P-s.C a)
def rate (s : Chain) (a : ℕ) (P p : V3) :=
  s.w a ⨯₃ coord s a P + s.R a *ᵥ (p-s.v a)
def rho (q : V3) := (q 2)⁻¹
def ray (q : V3) := rho q • q
def dray (q d : V3) := rho q • (d - d 2 • ray q)
def drho (q d : V3) := -(rho q)^2 * d 2
def anchor (q d : V3) (t : ℝ) :=
  (rho q + t*drho q d)⁻¹ • (ray q + t • dray q d)

theorem gauge (q d : V3) (hz : 0 < q 2) :
    ray q 2 = 1 ∧ dray q d 2 = 0 ∧ anchor q d 0 = q ∧
    HasDerivAt (anchor q d) d 0 := by
  have hr : rho q ≠ 0 := inv_ne_zero hz.ne'
  have hu : ray q 2 = 1 := by simp [ray,rho,hz.ne']
  refine ⟨hu,by simp [dray,hu],?_,?_⟩
  · simp [anchor,ray,hr,smul_smul]
  have hd : HasDerivAt (fun t : ℝ => rho q + t * drho q d) (drho q d) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (drho q d)).const_add (rho q))
  have h := (hd.inv (by simpa only [zero_mul,add_zero] using hr)).smul
    (affine (ray q) (dray q d))
  convert h using 1
  simp only [Pi.inv_apply,drho,dray,ray,zero_mul,add_zero,zero_smul,smul_add,smul_sub,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

def recover (s : Chain) (a : ℕ) (q : V3) (t : ℝ) :=
  (pose s t a).2 + (pose s t a).1ᵀ *ᵥ q

def landmark (s : Chain) (a : ℕ) (P p : V3) (t : ℝ) :=
  recover s a (anchor (coord s a P) (rate s a P p) t) t

theorem point_rate (s : Chain) (a : ℕ) (P p : V3) (hz : 0 < coord s a P 2) :
    landmark s a P p 0 = P ∧ HasDerivAt (landmark s a P p) p 0 := by
  obtain ⟨_,_,h0,hd⟩ := gauge _ (rate s a P p) hz
  constructor
  · rw [landmark,recover,pose_zero,h0]
    simp [coord,mulVec_mulVec,(s.proper a).1]
  · have h := (relative s a).2.fun_add ((relative s a).1.trans.mv hd)
    have e : s.v a + ((skew (s.w a) * s.R a)ᵀ *ᵥ coord s a P + (s.R a)ᵀ *ᵥ rate s a P p) = p := by
      rw [rate,← spin,transpose_mul,skew_transpose,← mulVec_mulVec,Matrix.neg_mulVec,
        ← mulVec_add,neg_add_cancel_left,mulVec_mulVec,(s.proper a).1,one_mulVec]
      abel
    simpa only [pose_zero,h0,e] using h

def localPoint (s : Chain) (a : ℕ) (q : V3) (t : ℝ) (i : ℕ) :=
  (pose s t i).1 *ᵥ (recover s a q t - (pose s t i).2)

theorem local_origin (s : Chain) (a : ℕ) (q : V3) (t : ℝ) :
    localPoint s a q t a = q := by
  rw [localPoint,recover,add_sub_cancel_left,mulVec_mulVec,
    Matrix.mul_eq_one_comm.mp (pose_proper s a t).1,one_mulVec]

theorem local_step (s : Chain) (a : ℕ) (q : V3) (t : ℝ) (i : ℕ) :
    localPoint s a q t (i+1) = edge s i t *ᵥ (localPoint s a q t i - offset s i t) := by
  simp only [localPoint,pose,← mulVec_mulVec,← sub_sub]
  rw [mulVec_sub (pose s t i).1,mulVec_mulVec _ (pose s t i).1,
    Matrix.mul_eq_one_comm.mp (pose_proper s i t).1,one_mulVec]

theorem path (s z : Chain) (a i : ℕ) (q : V3) (t r : ℝ)
    (h : ∀ j, min a i ≤ j → j < max a i →
      edge s j t = edge z j r ∧ offset s j t = offset z j r) :
    localPoint s a q t i = localPoint z a q r i := by
  have step (j) (hj : min a i ≤ j) (hj' : j < max a i) :
      localPoint s a q t (j+1) = localPoint z a q r (j+1) ↔
      localPoint s a q t j = localPoint z a q r j := by
    obtain ⟨he,ho⟩ := h j hj hj'
    have hp : Proper (edge z j r) := product _ _ (rot_proper _ _) (edge_proper _ _)
    have hi := Matrix.mulVec_injective_of_isUnit (A := edge z j r)
      ((isUnit_iff_isUnit_det _).mpr (by rw [hp.2];exact isUnit_one))
    rw [local_step,local_step,he,ho,hi.eq_iff,sub_left_inj]
  have base : localPoint s a q t a = localPoint z a q r a := by rw [local_origin,local_origin]
  by_cases ha : a ≤ i
  · have up (k : ℕ) (hk : a+k ≤ i) :
        localPoint s a q t (a+k) = localPoint z a q r (a+k) := by
      induction k with
      | zero => exact base
      | succ k ih => exact (step (a+k) (by omega) (by omega)).mpr (ih (by omega))
    simpa [Nat.add_sub_of_le ha] using up (i-a) (by omega)
  · have down (k : ℕ) (hk : i+k ≤ a) :
        localPoint s a q t (i+k) = localPoint z a q r (i+k) →
        localPoint s a q t i = localPoint z a q r i := by
      induction k with
      | zero => exact id
      | succ k ih => exact fun he => ih (by omega) ((step (i+k) (by omega) (by omega)).mp he)
    exact down (a-i) (by omega) (by rwa [Nat.add_sub_of_le (show i ≤ a by omega)])

theorem cancellation (s : Chain) (a i : ℕ) (P p : V3) (B : ℝ)
    (hz : 0 < coord s a P 2)
    (hu : dray (coord s a P) (rate s a P p) = 0) (hd : drho (coord s a P) (rate s a P p) = 0)
    (he : ∀ j, min a i ≤ j → j < max a i → alpha s j = 0 ∧ beta s j = 0) (t : ℝ) :
    Tracks.camera B ((pose s t i).1 *ᵥ (landmark s a P p t - (pose s t i).2)) =
      Tracks.camera B (coord s i P) := by
  let q := coord s a P
  have ht : anchor q (rate s a P p) t = q := by
    have e := (gauge _ (rate s a P p) hz).2.2.1
    simpa [q,anchor,hu,hd] using e
  have hl : localPoint s a q t i = localPoint s a q 0 i := by
    apply path
    intro j hj hk
    obtain ⟨h1,h2⟩ := he j hj hk
    have h0 : skew 0 = 0 := by ext u v;fin_cases u <;> fin_cases v <;> simp [skew]
    simp [edge,offset,h1,h2,rot,left,h0]
  have h0 : recover s a q 0 = P := by
    simp [q,recover,pose_zero,coord,mulVec_mulVec,(s.proper a).1]
  change Tracks.camera B (localPoint s a (anchor q (rate s a P p) t) t i) = _
  rw [ht,hl,localPoint,h0,pose_zero]
  rfl
end OSG.Pose
