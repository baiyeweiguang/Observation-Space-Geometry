import OSGFull.RefRankCuts
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]

omit [DecidableEq K] [DecidableEq P] in
theorem full_chart : Chart (orientation (K := K) (P := P)) sight :=
  ⟨orientation_rat,sight_rat,fun p => ⟨(0,p),orientation_zero p,sight_zero p⟩⟩

omit [DecidableEq K] [DecidableEq P] in
theorem parallel_chart :
    Chart (fun _ : Layout K P => identityRot K) (rays id) :=
  ⟨unit_rat,rays_rat id,fun p => ⟨p,rfl,rfl⟩⟩

/-- The exact-fit mixed Hessian rank formula holds simultaneously on
    every nonempty bipartition outside one proper polynomial zero set.
    Camera rotations use independent rational Cayley coordinates. -/
theorem reference (hK : 3 ≤ Fintype.card K) :
    Generic (fun s : Scene K P => Exact (orientation s) (sight s)) :=
  full_chart.all_cuts hK

theorem reference_parallel (hK : 3 ≤ Fintype.card K) :
    Generic (fun p : Layout K P => Exact (identityRot K) (rays id p)) :=
  parallel_chart.all_cuts hK

theorem RatAt.cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f : X → ℝ} (h : RatAt x f) : ContinuousAt f x := by
  obtain ⟨p,q,hp,hq,hn,he⟩ := h
  have hc := hq.smooth.continuous.continuousAt (x := x)
  apply (hp.smooth.continuous.continuousAt.div hc hn).congr
  filter_upwards [hc.eventually_ne hn] with y hy
  exact (he _ hy).symm

def visible (s : Scene K P) := ∀ a k, 0 < sight s a k 2

omit [DecidableEq K] [DecidableEq P] in
theorem visible_open : IsOpen {s : Scene K P | visible s} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  change ∀ᶠ y in 𝓝 s, ∀ a k, 0 < sight y a k 2
  exact eventually_all.mpr fun a => eventually_all.mpr fun k =>
    (sight_rat s a k 2).cont.eventually (lt_mem_nhds (hs a k))

omit [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P] in
theorem visible_nonempty : {s : Scene K P | visible s}.Nonempty := by
  let p : Layout K P := (fun _ => 0,fun _ => ![0,0,1])
  refine ⟨(0,p),fun a k => ?_⟩
  rw [sight_zero]
  simp [rays,p]

theorem reference_visible (hK : 3 ≤ Fintype.card K)
    (V : Set (Scene K P)) (ho : IsOpen V) (hv : (V ∩ {s | visible s}).Nonempty) :
    ∃ s ∈ V, visible s ∧ ∀ᶠ t in 𝓝 s, visible t ∧
      (∀ k, Proper (orientation t k)) ∧ Exact (orientation t) (sight t) := by
  obtain ⟨s,hs,he⟩ := (reference hK).in_open (ho.inter visible_open) hv
  refine ⟨s,hs.1,hs.2,?_⟩
  filter_upwards [visible_open.mem_nhds hs.2,he] with t ht hu
  exact ⟨ht,calibrated t,hu⟩

theorem real_rank (hK : 3 ≤ Fintype.card K) :
    ∃ s : Scene K P, visible s ∧ (hessian (orientation s) (sight s)).PosDef ∧
      ∀ A : Cut K, Optimal (orientation s) (sight s) A := by
  obtain ⟨s,hv,hs⟩ := (reference hK).in_open (visible_open (K := K) (P := P)) visible_nonempty
  exact ⟨s,hv,hs.self_of_nhds.2⟩

end OSG.RefRank
