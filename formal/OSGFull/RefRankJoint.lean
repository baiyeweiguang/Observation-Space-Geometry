import OSGFull.RefRankMovement
import OSGFull.RefRankStationary
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type}

def poseRate (s : Scene K P) (x : Params K) : Data K P := fun r =>
  ((lens (sight s r.1 r.2.1) * motion (sight s r.1 r.2.1)) *ᵥ
    fun j => x (r.2.1,j)) r.2.2

def jointErrors (s : Scene K P) (p : Params K × Points P) := errors s p.1 p.2

variable [Fintype K] [Fintype P] [DecidableEq P] {s : Scene K P}

def joint (s : Scene K P) (p : Params K × Points P) := loss s p.1 p.2

theorem combined_rate (hs : visible s) (x : Params K) (w : Points P) :
    fderiv ℝ (jointErrors s) (0,initial s) (x,w) =
      poseRate s x + stack (orientation s) (sight s) *ᵥ w := by
  have he : DifferentiableAt ℝ (jointErrors s) (0,initial s) :=
    (errors_smooth (valid_origin hs)).differentiableAt (by simp)
  apply (at_rate he (x,w)).unique
  refine hasDerivAt_pi.mpr ?_
  rintro ⟨a,i,k⟩
  let v : V3 := fun j => w (a,j)
  have hd := vector_rate s x a i v
  have hn : cameraVector s ((0:ℝ) • x) i (s.2.2 a + (0:ℝ) • v) 2 ≠ 0 := by
    simpa [vector_origin] using (hs a i).ne'
  have hp := projection_rate hd hn k
  rw [zero_smul,zero_smul,add_zero,vector_origin,mulVec_add,mulVec_mulVec,mulVec_mulVec,
    Pi.add_apply] at hp
  rw [Pi.add_apply,stack_apply]
  simp only [jointErrors,errors,residual,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,zero_add,initial,Pi.add_apply,Pi.smul_apply]
  exact hp.sub_const (projection (sight s a i) k)

theorem joint_second (hs : visible s) (x y : Params K) (v w : Points P) :
    second (joint s) (0,initial s) (x,v) (y,w) =
      (poseRate s x + stack (orientation s) (sight s) *ᵥ v) ⬝ᵥ
        (poseRate s y + stack (orientation s) (sight s) *ᵥ w) := by
  have he : joint s = least (jointErrors s) := funext fun p => loss_sq s p.1 p.2
  have hd : ContDiffAt ℝ 2 (jointErrors s) (0,initial s) :=
    (errors_smooth (valid_origin hs)).of_le (by simp)
  have hz : jointErrors s (0,initial s) = 0 := errors_origin s
  rw [second,he,least_second hd hz,combined_rate hs,combined_rate hs]

end OSG.RefRank
