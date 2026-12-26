import OSGFull.RefRankPhysical
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

omit [Fintype K] in
theorem range_camera {S : Train.Boxes K} (h : Train.box S ∈ 𝓝 0)
    (i : K) (u : Train.Camera) (hu : u ∈ S i) :
    ∃ x ∈ Train.box S, x i = u := by
  classical
  have hz : (0 : Train.Pose K) ∈ Train.box S := mem_of_mem_nhds h
  refine ⟨Function.update 0 i u,?_,Function.update_self _ _ _⟩
  intro j
  by_cases he : j = i
  · subst j; rwa [Function.update_self]
  rw [Function.update_of_ne he]
  exact hz j

theorem local_data (hs : visible s) :
    ∀ᶠ p : Train.Pose K × Points P in 𝓝 (0,initial s),
      physical s p.1 ≤ (∑ i, piece s i (p.1 i,p.2)) ∧
      ∀ i, ContDiffAt ℝ 2 (piece s i) (p.1 i,p.2) := by
  refine (physical_major hs).and (eventually_all.mpr fun i => ?_)
  have ht : Tendsto (fun p : Train.Pose K × Points P => (p.1 i,p.2))
      (𝓝 (0,initial s)) (𝓝 (0,initial s)) := by
    have hc : Continuous (fun p : Train.Pose K × Points P => (p.1 i,p.2)) := by fun_prop
    exact hc.tendsto _
  filter_upwards [ht.eventually (piece_smooth hs i)] with p hp
  exact hp.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

theorem latent [DecidableEq K] [DecidableEq P] (hs : visible s)
    (he : Exact (orientation s) (sight s)) :
    ∃ U ∈ 𝓝 (0 : Train.Pose K), ∃ W ∈ 𝓝 (initial s), ∀ S : Train.Boxes K,
      Train.box S ∈ 𝓝 0 → Train.box S ⊆ U →
      (∀ x ∈ Train.box S, ContDiffAt ℝ 2 (physical s) x) ∧
      Train.Latent (physical s) S W (piece s) := by
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp (local_data hs)
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
  let W := closedBall (initial s) r
  obtain ⟨z,hz,hz',hm⟩ := physical_selection hs he
  have hW : W ∈ 𝓝 (initial s) := closedBall_mem_nhds _ hr
  have ht := hz'.atPoint.continuousAt.tendsto
  rw [hz] at ht
  have hx : ∀ᶠ x in 𝓝 (0 : Train.Pose K), x ∈ A ∧ ContDiffAt ℝ ∞ (physical s) x ∧
      z x ∈ interior W ∧ physical s x = ∑ i, piece s i (x i,z x) :=
    (eventually_mem_set.mpr hA).and ((physical_smooth hs he).and
      ((ht.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hW))).and hm))
  refine ⟨_,hx,W,hW,?_⟩
  intro S hS hU
  refine ⟨fun x h' => (hU h').2.1.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)),
    isCompact_closedBall _ _,convex_closedBall _ _,⟨_,mem_of_mem_nhds hW⟩,?_,?_,?_⟩
  · rintro i ⟨v,b⟩ ⟨hv,hb⟩
    obtain ⟨x,hu,rfl⟩ := range_camera hS i v hv
    exact (h (show (x,b) ∈ A ×ˢ B from ⟨(hU hu).1,hsub hb⟩)).2 i
  · intro x hu w hw
    exact (h (show (x,w) ∈ A ×ˢ B from ⟨(hU hu).1,hsub hw⟩)).1
  · intro x hu
    exact ⟨z x,(hU hu).2.2⟩

end OSG.RefRank
