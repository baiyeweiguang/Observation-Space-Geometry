import OSGFull.RefRankCost
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem RatAt.smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → ℝ} (h : RatAt x f) : ContDiffAt ℝ ω f x := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := h
  have hc := hq.smooth.contDiffAt (x := x)
  apply (hp.smooth.contDiffAt.div hc hn).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually_ne hn] with y hy
  exact he _ hy

variable {K P : Type} [Fintype K]

theorem cam_rotation_rat (s : Scene K P) (x : Params K) (i : K) :
    MatRat x (fun y => cameraRot s y i) := by
  have h : VecRat x (fun y => -angular y i) :=
    fun j => (RatAt.coord x (fun y => y (i,1,j)) (by intros; rfl) (by intros; rfl) (by fun_prop)).neg
  exact h.rotation.mul (B := fun _ => orientation s i) (fun _ _ => RatAt.const _ _)

theorem center_smooth (s : Scene K P) (i : K) :
    ContDiff ℝ ω (fun x => cameraCenter s x i) := by
  refine contDiff_pi.mpr fun k => ?_
  simp only [cameraCenter,velocity,Pi.sub_apply,mulVec,dotProduct,Fin.sum_univ_three]
  fun_prop

theorem vector_smooth (s : Scene K P) (i : K) :
    ContDiff ℝ ω (fun p : Params K × V3 => cameraVector s p.1 i p.2) := by
  have hc := center_smooth s i
  have hr (k l : Axis) : ContDiff ℝ ω (fun x => cameraRot s x i k l) :=
    contDiff_iff_contDiffAt.mpr fun x => (cam_rotation_rat s x i k l).smooth
  refine contDiff_pi.mpr fun k => ?_
  simp only [cameraVector,mulVec,dotProduct,Fin.sum_univ_three,Pi.sub_apply]
  fun_prop

theorem projection_smooth {q : V3} (h : q 2 ≠ 0) :
    ContDiffAt ℝ ω projection q := by
  refine contDiffAt_pi.mpr fun i => ?_
  exact ContDiffAt.div (f := fun v : V3 => v i.castSucc) (g := fun v => v 2)
    (by fun_prop) (by fun_prop) h

theorem sample_smooth (s : Scene K P) (x : Params K) (i : K) (X : V3)
    (h : 0 < cameraVector s x i X 2) (k : Fin 2) :
    ContDiffAt ℝ ω (fun p : Params K × V3 => projection (cameraVector s p.1 i p.2) k) (x,X) := by
  have hv := (projection_smooth h.ne').comp (f := fun p : Params K × V3 =>
    cameraVector s p.1 i p.2) (x,X) (vector_smooth s i).contDiffAt
  exact contDiffAt_pi.mp hv k

variable [Fintype P]

def valid (s : Scene K P) (x : Params K) (z : Points P) :=
  ∀ a i, 0 < cameraVector s x i (fun j => z (a,j)) 2

omit [Fintype K] [Fintype P] in
theorem valid_origin {s : Scene K P} (h : visible s) : valid s 0 (initial s) := by
  intro a i
  change 0 < cameraVector s 0 i (s.2.2 a) 2
  rw [vector_origin]
  exact h a i

theorem errors_smooth {s : Scene K P} {x : Params K} {z : Points P}
    (h : valid s x z) : ContDiffAt ℝ ω (fun p : Params K × Points P => errors s p.1 p.2) (x,z) := by
  refine contDiffAt_pi.mpr fun r => ?_
  rcases r with ⟨a,i,k⟩
  let g := fun p : Params K × Points P => (p.1,fun j => p.2 (a,j))
  have hg : ContDiff ℝ ω g := by unfold g; fun_prop
  have hp := (sample_smooth s x i (fun j => z (a,j)) (h a i) k).comp
    (f := g) (x,z) hg.contDiffAt
  change ContDiffAt ℝ ω (fun p : Params K × Points P =>
    projection (cameraVector s p.1 i (fun j => p.2 (a,j))) k - projection (sight s a i) k) (x,z)
  exact hp.sub (contDiffAt_const (c := projection (sight s a i) k))

theorem loss_smooth_at {s : Scene K P} {x : Params K} {z : Points P}
    (h : valid s x z) : ContDiffAt ℝ ω (fun p : Params K × Points P => loss s p.1 p.2) (x,z) := by
  simp only [loss_sq]
  exact ContDiffAt.sum fun i _ => ((contDiffAt_pi.mp (errors_smooth h) i).pow 2).div_const 2

theorem loss_smooth {s : Scene K P} (hs : visible s) :
    ContDiffAt ℝ ω (fun p : Params K × Points P => loss s p.1 p.2) (0,initial s) :=
  loss_smooth_at (valid_origin hs)

theorem stationary (s : Scene K P) : fderiv ℝ (loss s 0) (initial s) = 0 := by
  have hm : IsLocalMin (loss s 0) (initial s) := by
    filter_upwards with w
    rw [loss_origin]
    exact loss_nonneg _ _ _
  exact hm.fderiv_eq_zero

end OSG.RefRank
