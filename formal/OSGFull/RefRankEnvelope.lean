import OSGFull.RefRankPairings
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [Fintype K] [Fintype P]

structure Profile (s : Scene K P) (z : Params K → Points P) (F : Params K → ℝ) : Prop where
  origin : z 0 = initial s
  smooth : ContDiffAt ℝ 2 z 0
  optimum : ∀ᶠ x in 𝓝 0, IsLocalMin (loss s x) (z x) ∧ F x = loss s x (z x)

variable {s : Scene K P} {z : Params K → Points P} {F : Params K → ℝ}

theorem Profile.regular (h : Profile s z F) (hs : visible s) :
    ContDiffAt ℝ 2 (joint s) (0,z 0) := by
  rw [h.origin]
  exact (loss_smooth hs).of_le (by simp)

variable [DecidableEq K]

def cutMatrix (A : Cut K) (F : Params K → ℝ) (x : Params K) :
    Matrix (↥A.1 × DOF) (↥(A.1ᶜ) × DOF) ℝ :=
  Matrix.of fun i j => second F x (basisVector j.1.val j.2) (basisVector i.1.val i.2)

variable [DecidableEq P]

omit [DecidableEq K] in
theorem Profile.normal (h : Profile s z F) (hs : visible s) (v : Params K) (w : Points P) :
    (poseRate s v + stack (orientation s) (sight s) *ᵥ fderiv ℝ z 0 v) ⬝ᵥ
      (stack (orientation s) (sight s) *ᵥ w) = 0 := by
  have he := stationary_second (z := z) (h.regular hs) (h.smooth.differentiableAt (by norm_num))
    (h.optimum.mono fun _ hg => hg.1) v w
  rw [h.origin,joint_second hs,pose_zero,zero_add] at he
  exact he

omit [DecidableEq K] in
theorem Profile.reduced (h : Profile s z F) (hs : visible s) (v w : Params K) :
    second F 0 v w =
      (poseRate s v + stack (orientation s) (sight s) *ᵥ fderiv ℝ z 0 v) ⬝ᵥ poseRate s w := by
  have he := envelope_second (F := F) (z := z) (h.regular hs) h.smooth
    (h.optimum.mono fun _ hg => hg.1) (h.optimum.mono fun _ hg => hg.2) v w
  rw [h.origin,joint_second hs,mulVec_zero,add_zero] at he
  exact he

omit [DecidableEq K] in
theorem Profile.response (h : Profile s z F) (hs : visible s) (v : Params K) :
    hessian (orientation s) (sight s) *ᵥ fderiv ℝ z 0 v =
      -((stack (orientation s) (sight s))ᵀ *ᵥ poseRate s v) := by
  have hz (w : Points P) := h.normal hs v w
  have he : (stack (orientation s) (sight s))ᵀ *ᵥ
      (poseRate s v + stack (orientation s) (sight s) *ᵥ fderiv ℝ z 0 v) = 0 := by
    funext i
    specialize hz (Pi.single i 1)
    rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_single,mul_one] at hz
    exact hz
  rw [mulVec_add,mulVec_mulVec] at he
  exact eq_neg_of_add_eq_zero_right he

theorem Profile.solve (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) (i : K) (d : DOF) :
    fderiv ℝ z 0 (basisVector i d) =
      (-(hessian (orientation s) (sight s))⁻¹) *ᵥ
        (block (orientation s) (sight s)).col (i,d) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp he.2.1.isUnit
  have hr := h.response hs (basisVector i d)
  rw [coupling] at hr
  rw [neg_mulVec,← mulVec_neg,← hr,mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]

end OSG.RefRank
