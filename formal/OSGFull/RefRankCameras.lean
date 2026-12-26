import OSGFull.RefRankTriangulation
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

abbrev Scene (K P : Type) := (K → V3) × Layout K P
variable {K P : Type}

def orientation (s : Scene K P) (i : K) := Pose.rot (s.1 i) 1

def sight (s : Scene K P) (a : P) (i : K) := orientation s i *ᵥ (s.2.2 a - s.2.1 i)

theorem calibrated (s : Scene K P) (i : K) : Proper (orientation s i) := Pose.rot_proper _ _

theorem orientation_zero (p : Layout K P) :
    orientation (0,p) = identityRot K := by
  funext k
  change Pose.rot 0 1 = 1
  simp [Pose.rot,Pose.left,Pose.skew,show (!![0,0,0;0,0,0;0,0,0] : M3) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> rfl]

theorem sight_zero (p : Layout K P) : sight (0,p) = rays id p := by
  funext a k
  rw [sight,orientation_zero]
  exact one_mulVec _

variable [Fintype K] [Fintype P]

theorem orientation_rat (s : Scene K P) (k : K) :
    MatRat s (fun z => orientation z k) := by
  have h : VecRat s (fun z => z.1 k) :=
    fun i => RatAt.coord s (fun z => z.1 k i) (by intros; rfl) (by intros; rfl) (by fun_prop)
  exact h.rotation

theorem sight_rat (s : Scene K P) (a : P) (k : K) : VecRat s (fun z => sight z a k) := by
  have h : VecRat s (fun z => z.2.2 a) :=
    fun i => RatAt.coord s (fun z => z.2.2 a i) (by intros; rfl) (by intros; rfl) (by fun_prop)
  have g : VecRat s (fun z => z.2.1 k) :=
    fun i => RatAt.coord s (fun z => z.2.1 k i) (by intros; rfl) (by intros; rfl) (by fun_prop)
  exact (orientation_rat s k).mv (h.sub g)

variable {I J : Type} [DecidableEq P] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem swap_block (f : I → K) (g : J → K) (U : K → M3) (q : P → K → V3) :
    (crossBlock f g U q)ᵀ = crossBlock g f U q := by
  unfold crossBlock mixed hessian
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_neg,transpose_nonsing_inv,
    transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem swap_rank (f : I → K) (g : J → K) (U : K → M3) (q : P → K → V3) :
    (crossBlock f g U q).rank = (crossBlock g f U q).rank := by
  rw [← Matrix.rank_transpose,swap_block]

end OSG.RefRank
