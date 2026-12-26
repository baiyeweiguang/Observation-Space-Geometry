import OSGFull.RelativePath
open Matrix ObsGeom OSG.Tracks
noncomputable section
namespace OSG.Cloud

structure Cam where
  R : M3
  C : V3
  rot : Proper R

def atCam (a : Cam) (p : V3) := a.R *ᵥ (p - a.C)
def J (B : ℝ) (a : Cam) (p : V3) := screen B (atCam a p) * a.R
def c (B : ℝ) (q : V3) : V3 := ![q 2/B,0,-(q 2/B)]
def v (B : ℝ) (q q' : V3) := camera B q' - camera B q
def s (B : ℝ) (q q' : V3) := 1 + c B q ⬝ᵥ v B q q'
def w (B : ℝ) (q q' : V3) := (s B q q')⁻¹ • v B q q'
def x (B : ℝ) (a b : Cam) (p p' : V3) :=
  (J B a p)⁻¹ *ᵥ w B (atCam a p) (atCam b p')

theorem scale (B : ℝ) (q q' : V3) (h : 0 < B) (hz : 0 < q 2) (hz' : 0 < q' 2) :
    s B q q' = q 2 / q' 2 := by
  simp [s,c,v,camera,shift,pix,dotProduct,Fin.sum_univ_three]
  field_simp
  ring

theorem basis (B : ℝ) (q q' : V3) (h : 0 < B) (hz : 0 < q 2) (hz' : 0 < q' 2) :
    w B q q' = screen B q *ᵥ (q'-q) := by
  funext j
  rw [w,scale _ _ _ h hz hz',screen_mul]
  simp only [Pi.smul_apply,smul_eq_mul,v,camera,Pi.sub_apply]
  field_simp
  ring

theorem proper_change (a b : Cam) : Proper (a.Rᵀ * b.R) :=
  Pose.product _ _ (proper_transpose a.rot) b.rot

theorem jacobian (B : ℝ) (a : Cam) (p : V3) (hb : 0 < B) (hz : 0 < atCam a p 2) :
    IsUnit (J B a p).det := by
  rw [J,det_mul,a.rot.2,mul_one]
  exact (isUnit_iff_isUnit_det _).mp (invertible_screen _ _ hb hz)

theorem backproject (B : ℝ) (a b : Cam) (p p' : V3) (hb : 0 < B)
    (hz : 0 < atCam a p 2) (hz' : 0 < atCam b p' 2) :
    p + x B a b p p' = (a.Rᵀ * b.R) *ᵥ p' + (a.C-(a.Rᵀ * b.R) *ᵥ b.C) := by
  have hd : atCam b p' - atCam a p =
      a.R *ᵥ (a.Rᵀ *ᵥ atCam b p' - (p-a.C)) := by
    rw [mulVec_sub,mulVec_mulVec,Matrix.mul_eq_one_comm.mp a.rot.1,one_mulVec]
    rfl
  rw [x,basis B _ _ hb hz hz',hd,mulVec_mulVec _ (screen B _),← J,mulVec_mulVec,
    nonsing_inv_mul _ (jacobian B a p hb hz),one_mulVec,atCam,mulVec_mulVec,mulVec_sub]
  abel

def rational (B : ℝ) (q q' n : V3) :=
  s B q q' * (w B q q' ⬝ᵥ (vecMulVec (c B q) n + vecMulVec n (c B q)) *ᵥ w B q q')

theorem force (B : ℝ) (a b : Cam) (p p' f : V3) (hb : 0 < B)
    (hz : 0 < atCam a p 2) (hz' : 0 < atCam b p' 2) :
    let n := (J B a p)⁻¹ᵀ *ᵥ f
    let q := atCam a p
    let q' := atCam b p'
    2 * (n ⬝ᵥ v B q q') = 2 * (f ⬝ᵥ x B a b p p') + rational B q q' n := by
  intro n q q'
  have hs : s B q q' ≠ 0 := by rw [scale B _ _ hb hz hz']; exact (div_pos hz hz').ne'
  have hn : f ⬝ᵥ x B a b p p' = n ⬝ᵥ w B q q' := by
    rw [x,dotProduct_mulVec,← mulVec_transpose]
  have ht (u z : ℝ) : MulOpposite.op u • z = z * u := rfl
  rw [hn,rational,Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul,ht,ht,
    dotProduct_comm (w B q q') (c B q),dotProduct_comm (w B q q') n]
  simp only [w,dotProduct_smul,smul_eq_mul]
  field_simp
  unfold s
  ring
end OSG.Cloud
