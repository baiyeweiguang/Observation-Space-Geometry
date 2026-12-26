import OSGFull.RefRankIntersect
open Matrix ObsGeom Filter Set
open scoped Topology
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P]

theorem valid_near {s : Scene K P} (hs : visible s) :
    ∀ᶠ p : Params K × Points P in 𝓝 (0,initial s), valid s p.1 p.2 := by
  unfold valid
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro i
  have hc : Continuous (fun p : Params K × Points P =>
      cameraVector s p.1 i (fun j => p.2 (a,j)) 2) :=
    (continuous_apply 2).comp ((vector_smooth s i).continuous.comp
      (f := fun p : Params K × Points P => (p.1,fun j => p.2 (a,j))) (by fun_prop))
  exact hc.continuousAt.eventually (lt_mem_nhds (valid_origin hs a i))

omit [Fintype P] in
theorem ray_continuous (s : Scene K P) (a : P) (i : K) : Continuous (axisRay s a i) := by
  have hr (k l : Axis) : Continuous (fun p : Samples K P => cameraRot s p.1 i k l) :=
    (continuous_iff_continuousAt.mpr fun x => (cam_rotation_rat s x i k l).smooth.continuousAt).comp
      continuous_fst
  refine continuous_pi (fun k => ?_)
  simp only [axisRay,mulVec,dotProduct,Fin.sum_univ_three,transpose_apply]
  change Continuous (fun p : Samples K P =>
    cameraRot s p.1 i 0 k * (p.2 (a,i,0) + projection (sight s a i) 0) +
    cameraRot s p.1 i 1 k * (p.2 (a,i,1) + projection (sight s a i) 1) +
    cameraRot s p.1 i 2 k * 1)
  fun_prop

theorem cross_continuous {A : Type} [TopologicalSpace A] {x y : A → V3}
    (hx : Continuous x) (hy : Continuous y) (k : Axis) :
    Continuous (fun a => (x a ⨯₃ y a) k) := by
  fin_cases k <;> simp [cross_apply] <;> fun_prop

omit [Fintype P] in
theorem wedge_continuous (s : Scene K P) (a : P) (i j : K) (k : Axis) :
    Continuous (fun p => wedge s a i j p k) :=
  cross_continuous (ray_continuous s a i) (ray_continuous s a j) k

omit [Fintype P] in
theorem intersect_cont (s : Scene K P) (a : P) (i j : K) (k : Axis)
    (hn : wedge s a i j 0 k ≠ 0) : ContinuousAt (intersect s a i j k) 0 := by
  have hc (l : K) : Continuous (fun p : Samples K P => cameraCenter s p.1 l) :=
    (center_smooth s l).continuous.comp continuous_fst
  exact (((cross_continuous ((hc j).sub (hc i)) (ray_continuous s a j) k).continuousAt.div
    (wedge_continuous s a i j k).continuousAt hn).smul
    (ray_continuous s a i).continuousAt).add (hc i).continuousAt

theorem residual_bound (s : Scene K P) (x : Params K) (Z : Points P)
    {r : ℝ} (hr : 0 < r) (h : loss s x Z < r^2/2) : dist (errors s x Z) 0 < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq,Pi.zero_apply,sub_zero]
  have he : (errors s x Z i)^2 / 2 ≤ loss s x Z := by
    rw [loss_sq]
    exact Finset.single_le_sum (f := fun j => (errors s x Z j)^2/2)
      (fun j _ => by positivity) (Finset.mem_univ _)
  nlinarith [sq_abs (errors s x Z i)]

/-- Two nonparallel rays per point give a continuous inverse on all
feasible small residuals. Arbitrarily distant competing points are included. -/
theorem localize {s : Scene K P} (hs : visible s)
    (ht : ∀ a, ∃ i j, (s.2.2 a - s.2.1 i) ⨯₃ (s.2.2 a - s.2.1 j) ≠ 0)
    {U : Set (Points P)} (hu : U ∈ 𝓝 (initial s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 (0:Params K), ∀ Z,
      valid s x Z → loss s x Z < δ → Z ∈ U := by
  choose i j h using ht
  choose k hn using fun a => wedge_ne hs a (i a) (j a) (h a)
  let recov : Samples K P → Points P :=
    fun p r => intersect s r.1 (i r.1) (j r.1) (k r.1) p r.2
  have hc : ContinuousAt recov 0 := continuousAt_pi.mpr fun r =>
    continuousAt_pi.mp (intersect_cont s r.1 _ _ _ (hn r.1)) r.2
  have exact_rec (x : Params K) (Z : Points P) (hv : valid s x Z)
      (he : ∀ a, wedge s a (i a) (j a) (x,errors s x Z) (k a) ≠ 0) :
      recov (x,errors s x Z) = Z :=
    funext fun r => congrFun (intersect_exact hv r.1 _ _ _ (he r.1)) r.2
  have horig : recov 0 = initial s := by
    have he := exact_rec 0 (initial s) (valid_origin hs) (by rw [errors_origin];exact hn)
    rw [errors_origin] at he
    exact he
  have hm : ∀ᶠ p in 𝓝 (0 : Samples K P), recov p ∈ U :=
    hc.eventually (show ∀ᶠ Z in 𝓝 (recov 0), Z ∈ U from by rw [horig];exact hu)
  have hg : ∀ᶠ p in 𝓝 (0 : Samples K P), ∀ a, wedge s a (i a) (j a) p (k a) ≠ 0 :=
    eventually_all.mpr fun a => (wedge_continuous s a _ _ _).continuousAt.eventually_ne (hn a)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hm.and hg)
  refine ⟨r^2/2,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Params K) hr] with x hx
  intro Z hv he
  obtain ⟨hZ,hw⟩ := hb (y := (x,errors s x Z))
    (by rw [Prod.dist_eq];exact max_lt hx (residual_bound s x Z hr he))
  rwa [exact_rec x Z hv hw] at hZ

end OSG.RefRank
