import OSGFull.DepthTreeData
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

variable {B : Type} [CommRing B] {v w g : Frame B}

theorem row_det (R : Mat3 B) : R 0 ⬝ᵥ cross23 R = R.det := by
  simp [cross23,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_three]
  ring

theorem Good.unit (h : Good v) : IsUnit (sc v) :=
  isUnit_iff_exists_inv.mpr ⟨iv v,h.1⟩
theorem Good.orth (h : Good v) : (rot v)ᵀ * rot v = 1 := h.2.2.1
theorem Good.rev (h : Good v) : rot v * (rot v)ᵀ = 1 := Matrix.mul_eq_one_comm.mp h.orth
theorem Good.det (h : Good v) : (rot v).det=1 := by
  rw [← row_det,← h.2.2.2.1]
  exact h.2.2.2.2

def make (s r : B) (R : Mat3 B) (t : Vec B) : Frame B
  | .scale => s
  | .inv => r
  | .rot i j => R i j
  | .lin i j => s*R i j
  | .trans i => t i
  | .axis i => cross23 R i

theorem good_make (s r : B) (R : Mat3 B) (t : Vec B) (hs : s*r=1)
    (ho : Rᵀ*R=1) (hd : R.det=1) : Good (make s r R t) :=
  ⟨hs,rfl,ho,rfl,(row_det _).trans hd⟩

theorem frame_ext (hv : Good v) (hw : Good w) (hs : sc v=sc w)
    (hr : rot v=rot w) (ht : tr v=tr w) : v=w := by
  have hi : iv v=iv w := hv.unit.mul_right_inj.mp (hv.1.trans (by rw [hs,hw.1]))
  have ha : lin v=lin w := by rw [hv.2.1,hw.2.1,hs,hr]
  have hx : axis v=axis w := by rw [hv.2.2.2.1,hw.2.2.2.1,hr]
  funext k
  cases k with
  | scale => exact hs
  | inv => exact hi
  | rot i j => exact congrArg (fun R : Mat3 B => R i j) hr
  | lin i j => exact congrArg (fun R : Mat3 B => R i j) ha
  | trans i => exact congrFun ht i
  | axis i => exact congrFun hx i

def undo (v : Frame B) (x : Vec B) := iv v • ((rot v)ᵀ *ᵥ (x - tr v))

theorem Good.undo_act (h : Good v) (x : Vec B) : undo v (act v x) = x := by
  rw [undo,act,add_sub_cancel_right,h.2.1,smul_mulVec,mulVec_smul,mulVec_mulVec,h.orth,
    one_mulVec,smul_smul,mul_comm,h.1,one_smul]

theorem Good.act_undo (h : Good v) (x : Vec B) : act v (undo v x) = x := by
  rw [act,undo,h.2.1,smul_mulVec,mulVec_smul,mulVec_mulVec,h.rev,one_mulVec,
    smul_smul,h.1,one_smul,sub_add_cancel]

theorem Good.inj (h : Good v) : Function.Injective (act v) :=
  Function.LeftInverse.injective h.undo_act

def relative (v w : Frame B) : Frame B :=
  make (iv v * sc w) (iv w * sc v) ((rot v)ᵀ * rot w) (undo v (tr w))

theorem good_relative (hv : Good v) (hw : Good w) : Good (relative v w) := by
  apply good_make
  · calc
      _ = (sc v*iv v)*(sc w*iv w) := by ring
      _ = 1 := by rw [hv.1,hw.1,one_mul]
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (rot v),hv.rev,
      Matrix.one_mul,hw.orth]
  · rw [det_mul,det_transpose,hv.det,hw.det,one_mul]

theorem compose_relative (hv : Good v) (w : Frame B) : Compose v w (relative v w) := by
  change sc w = sc v*(iv v * sc w) ∧ rot w = rot v*((rot v)ᵀ * rot w) ∧
    tr w = act v (undo v (tr w))
  rw [← mul_assoc,hv.1,one_mul,← Matrix.mul_assoc,hv.rev,Matrix.one_mul,hv.act_undo]
  exact ⟨rfl,rfl,rfl⟩

theorem compose_act (hv : Good v) (hw : Good w) (hg : Good g)
    (hc : Compose v w g) (x : Vec B) : act w x = act v (act g x) := by
  have ha : lin w = lin v * lin g := by
    rw [hw.2.1,hv.2.1,hg.2.1,hc.1,hc.2.1,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [act,act,act,ha,hc.2.2,act,mulVec_add,mulVec_mulVec,add_assoc]

theorem unique_link (hv : Good v) (hw : Good w) (hg : Good g)
    (hc : Compose v w g) : g = relative v w := by
  have hr := compose_relative hv w
  refine frame_ext hg (good_relative hv hw)
    (hv.unit.mul_right_inj.mp (hc.1.symm.trans hr.1)) ?_
    (hv.inj (hc.2.2.symm.trans hr.2.2))
  have h := congrArg (fun M => (rot v)ᵀ*M) (hc.2.1.symm.trans hr.2.1)
  simpa only [← Matrix.mul_assoc,hv.orth,Matrix.one_mul] using h

theorem relative_camera (hv : Good v) (h : rot v=rot w) (e : tr v=tr w) :
    Camera (relative v w) := by
  change (rot v)ᵀ*rot w=1 ∧ undo v (tr w)=0
  rw [← h,← e,hv.orth,undo,sub_self,mulVec_zero,smul_zero]
  exact ⟨rfl,rfl⟩

end OSG.DepthTree
