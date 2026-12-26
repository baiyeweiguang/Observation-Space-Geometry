import OSGFull.RefRankLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type}

def rayAt (s : Scene K P) (x : Params K) (w : Points P) (a : P) (i : K) :=
  (fun j => w (a,j)) - cameraCenter s x i

def pointJac (s : Scene K P) (x : Params K) (w : Points P) (a : P) (i : K) (v : V3) :=
  lens (cameraVector s x i (fun j => w (a,j))) *ᵥ (cameraRot s x i *ᵥ v)

theorem jac_ray (s : Scene K P) (x : Params K) (w : Points P) (a : P) (i : K) :
    pointJac s x w a i (rayAt s x w a i) = 0 :=
  lens_orthogonal _

variable [Fintype K] [Fintype P] {s : Scene K P} {x : Params K} {w : Points P}

theorem valid_local (h : valid s x w) :
    ∀ᶠ p : Params K × Points P in 𝓝 (x,w), valid s p.1 p.2 := by
  unfold valid
  refine eventually_all.mpr fun a => eventually_all.mpr fun i => ?_
  have ht : Continuous (fun p : Params K × Points P =>
      cameraVector s p.1 i (fun j => p.2 (a,j))) :=
    (vector_smooth s i).continuous.comp (f := fun p : Params K × Points P =>
      (p.1,fun j => p.2 (a,j))) (by fun_prop)
  exact ((continuous_apply 2).comp ht).continuousAt.eventually (lt_mem_nhds (h a i))

theorem errors_vertical (h : valid s x w) (v : Points P) (a : P) (i : K) (k : Fin 2) :
    fderiv ℝ (jointErrors s) (x,w) (0,v) (a,i,k) =
      pointJac s x w a i (fun j => v (a,j)) k := by
  have hd : DifferentiableAt ℝ (jointErrors s) (x,w) :=
    (errors_smooth h).differentiableAt (by simp)
  apply (hasDerivAt_pi.mp (at_rate hd (0,v)) (a,i,k)).unique
  have hv := vector_shift s x i (fun j => w (a,j)) (fun j => v (a,j))
  have hn : cameraVector s x i ((fun j => w (a,j)) + (0 : ℝ) • (fun j => v (a,j))) 2 ≠ 0 :=
    by simpa using (h a i).ne'
  have hh := projection_rate hv hn k
  rw [zero_smul,add_zero] at hh
  simp only [along,jointErrors,errors,residual,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,Pi.add_apply,Pi.smul_apply]
  exact hh.sub_const (projection (sight s a i) k)

variable [DecidableEq P]

def onlyPoint (a : P) (v : V3) : Points P := fun r => if r.1 = a then v r.2 else 0

omit [Fintype P] in
theorem onlyPoint_at (a : P) (v : V3) :
    (fun j => onlyPoint a v (a,j)) = v := by simp [onlyPoint]

theorem jac_continuous (h : valid s x w) (a : P) (i : K) (v : V3) (k : Fin 2) :
    ContinuousAt (fun p : Params K × Points P => pointJac s p.1 p.2 a i v k) (x,w) := by
  have hd : ContDiffAt ℝ 2 (jointErrors s) (x,w) := (errors_smooth h).of_le (by simp)
  have hc := (hd.fderiv_right (m := 1) (by norm_num)).continuousAt
  have he := (hc.clm_apply (continuousAt_const (y := (0,onlyPoint a v))))
  apply ((continuous_apply (a,i,k)).continuousAt.comp he).congr
  filter_upwards [valid_local h] with p hp
  simp only [Function.comp_apply,errors_vertical hp,onlyPoint_at]

def rayGradient (s : Scene K P) (x : Params K) (w : Points P) (a : P) (i : K) (v : V3) :=
  ∑ k, errors s x w (a,i,k) * pointJac s x w a i v k

theorem vertical_rate (h : valid s x w) (a : P) (v : V3) :
    fderiv ℝ (joint s) (x,w) (0,onlyPoint a v) =
      ∑ i, rayGradient s x w a i v := by
  have hd : ContDiffAt ℝ 2 (jointErrors s) (x,w) := (errors_smooth h).of_le (by simp)
  have he : joint s = least (jointErrors s) := funext fun p => loss_sq s p.1 p.2
  rw [he,least_first hd,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [Fintype.sum_prod_type,errors_vertical h,onlyPoint_at]
    rfl
  · intro b _ hb
    have hz : (fun j => onlyPoint a v (b,j)) = 0 := by ext; simp [onlyPoint,hb]
    simp only [errors_vertical h,hz,pointJac,mulVec_zero,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero]
  · simp

theorem gradient_continuous (h : valid s x w) (a : P) (i : K) (v : V3) :
    ContinuousAt (fun p : Params K × Points P => rayGradient s p.1 p.2 a i v) (x,w) := by
  have hh (k : Fin 2) : ContinuousAt (fun p : Params K × Points P =>
      errors s p.1 p.2 (a,i,k) * pointJac s p.1 p.2 a i v k) (x,w) :=
    ((continuous_apply (a,i,k)).continuousAt.comp
      (errors_smooth h).continuousAt).mul (jac_continuous h a i v k)
  simp only [rayGradient,Fin.sum_univ_two]
  exact (hh 0).add (hh 1)

end OSG.RefRank
