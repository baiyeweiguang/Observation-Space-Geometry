import OSGFull.Cayley
open Matrix ObsGeom
noncomputable section
namespace OSG.Pose

theorem matRate.mul {A B : ℝ → M3} {a b : M3} (hA : matRate A a) (hB : matRate B b) :
    matRate (fun t => A t * B t) (a * B 0 + A 0 * b) := by
  intro i j
  exact Curvature.pairing (fun s => A s i) (fun s k => B s k j)
    (a i) (fun k => b k j) 0 (hA i) (fun k => hB k j)

theorem matRate.mv {A : ℝ → M3} {a : M3} {x : ℝ → V3} {v : V3}
    (ha : matRate A a) (hx : HasDerivAt x v 0) :
    HasDerivAt (fun t => A t *ᵥ x t) (a *ᵥ x 0 + A 0 *ᵥ v) 0 := by
  exact hasDerivAt_pi.mpr fun i => Curvature.pairing (fun s => A s i) x
    (a i) v 0 (ha i) (hasDerivAt_pi.mp hx)

theorem matRate.trans {A : ℝ → M3} {a : M3} (ha : matRate A a) :
    matRate (fun t => (A t)ᵀ) aᵀ := fun i j => ha j i

theorem product (R U : M3) (hr : Proper R) (hu : Proper U) : Proper (R*U) := by
  constructor
  · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ Rᵀ R,hr.1,Matrix.mul_one,hu.1]
  · rw [det_mul,hr.2,hu.2,one_mul]

theorem affine (p d : V3) : HasDerivAt (fun t : ℝ => p+t • d) d 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add p

theorem world (R : M3) (C w v P u : V3) :
    matRate (fun t => rot w t * R) (skew w * R) ∧
    HasDerivAt (fun t : ℝ => C+t • v) v 0 ∧ HasDerivAt (fun t : ℝ => P+t • u) u 0 := by
  have hc : matRate (fun _ => R) 0 := fun i j => hasDerivAt_const _ _
  exact ⟨by simpa using (rot_rate w).mul hc,affine C v,affine P u⟩

structure Chain where
  R : ℕ → M3
  C : ℕ → V3
  w : ℕ → V3
  v : ℕ → V3
  proper : ∀ i, Proper (R i)
  fixedW : w 0 = 0
  fixedV : v 0 = 0

variable (s : Chain)
def A (i : ℕ) := s.R (i+1) * (s.R i)ᵀ
def b (i : ℕ) := s.R i *ᵥ (s.C (i+1) - s.C i)
def alpha (i : ℕ) := s.w (i+1) - A s i *ᵥ s.w i
def beta (i : ℕ) := s.w i ⨯₃ b s i + s.R i *ᵥ (s.v (i+1)-s.v i)
def edge (i : ℕ) (t : ℝ) := rot (alpha s i) t * A s i
def offset (i : ℕ) (t : ℝ) := b s i + t • beta s i

def pose (t : ℝ) : ℕ → M3 × V3
| 0 => (s.R 0,s.C 0)
| i+1 =>
  let q := pose t i
  (edge s i t * q.1, q.2 + q.1ᵀ *ᵥ offset s i t)

theorem edge_proper (i : ℕ) : Proper (A s i) :=
  product _ _ (s.proper _) (proper_transpose (s.proper _))

theorem pose_proper (i : ℕ) (t : ℝ) : Proper (pose s t i).1 := by
  induction i with
  | zero => exact s.proper 0
  | succ i ih => exact product _ _ (product _ _ (rot_proper _ _) (edge_proper s i)) ih

theorem compose_A (i : ℕ) : A s i * s.R i = s.R (i+1) := by
  rw [A,Matrix.mul_assoc,(s.proper i).1,Matrix.mul_one]

theorem pose_zero (i : ℕ) : pose s 0 i = (s.R i,s.C i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [pose,ih,edge,rot_zero,Matrix.one_mul,compose_A,offset,zero_smul,add_zero,b,
      mulVec_mulVec,(s.proper i).1,one_mulVec,add_sub_cancel]

theorem angular (i : ℕ) :
    skew (alpha s i) * A s i * s.R i + A s i * (skew (s.w i) * s.R i) =
    skew (s.w (i+1)) * s.R (i+1) := by
  rw [alpha,spin_sub,Matrix.sub_mul,spin_transport _ _ (edge_proper s i),Matrix.sub_mul,
    Matrix.mul_assoc (A s i),sub_add_cancel,Matrix.mul_assoc,compose_A]

theorem linear (i : ℕ) :
    s.v i + ((skew (s.w i) * s.R i)ᵀ *ᵥ b s i + (s.R i)ᵀ *ᵥ beta s i) =
    s.v (i+1) := by
  rw [beta,← spin,transpose_mul,skew_transpose,← mulVec_mulVec,Matrix.neg_mulVec,
    ← mulVec_add,neg_add_cancel_left,mulVec_mulVec,(s.proper i).1,one_mulVec]
  abel

theorem relative (i : ℕ) :
    matRate (fun t => (pose s t i).1) (skew (s.w i) * s.R i) ∧
    HasDerivAt (fun t => (pose s t i).2) (s.v i) 0 := by
  induction i with
  | zero =>
    rw [s.fixedW,s.fixedV,show skew 0 = 0 from by
      ext i j;fin_cases i <;> fin_cases j <;> simp [skew],Matrix.zero_mul]
    exact ⟨fun i j => hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ i ih =>
    have hrot : matRate (edge s i) (skew (alpha s i) * A s i) :=
      (world _ 0 _ 0 0 0).1
    have hpos : HasDerivAt (offset s i) (beta s i) 0 := affine _ _
    constructor
    · have h := hrot.mul ih.1
      simpa only [pose_zero,show edge s i 0 = A s i by simp [edge,rot_zero],angular] using h
    · have h := ih.2.fun_add (ih.1.trans.mv hpos)
      simpa only [pose_zero,show offset s i 0 = b s i by simp [offset],linear] using h
end OSG.Pose
