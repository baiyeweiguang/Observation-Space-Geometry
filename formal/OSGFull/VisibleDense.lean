import OSGFull.VisibleMove
import OSGFull.LocalChartAtBranch
noncomputable section
open OSG.Four OSG.LocalFamily OSG.Border Matrix Set Filter ObsGeom
open scoped ContDiff Topology
namespace OSG.Visible

variable {A B : Type} [Fintype A] [Fintype B] {s : Model A B}

theorem deformation (hs : Good s) :
    ∃ y : ℝ → Model A B, y 0 = s ∧ y 1 = clone witness ∧
      ∀ t ∈ Icc (0:ℝ) 1, Good (y t) ∧ ContDiffAt ℝ ω y t := by
  let w : Model A B := clone witness
  have ex := lift_camera hs
  dsimp only at ex
  choose f a ha hb hc hd he using ex
  let y : ℝ → Model A B := fun t =>
    (fun i => f i t,fun i => a i t,fun j => lerp (P s j) (P w j) t)
  refine ⟨y,?_,?_,fun t ht => ⟨?_,?_⟩⟩
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext hc) (funext fun j => ?_))
    · exact Matrix.ext_iff.mpr (ha i) |> fun h => funext fun j => funext (h j)
    · change lerp (P s j) (P w j) 0 = P s j
      simp [lerp]
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext hd) (funext fun j => ?_))
    · exact Matrix.ext_iff.mpr (hb i) |> fun h => funext fun j => funext (h j)
    · change lerp (P s j) (P w j) 1 = P w j
      simp [lerp]
  · refine ⟨(he _ t ht).2.2.2.2 rfl,fun i => (he i t ht).1,
      fun e => (he e.1 t ht).2.2.2.1 e.2,?_⟩
    have hw : Good w := destination
    change (1-t)*P s (.inl 0) 2+t*P w (.inl 0) 2 = 1
    rw [hs.2.2.2,hw.2.2.2];ring
  · apply ContDiffAt.prodMk
    · exact contDiffAt_pi.mpr fun i => (he i t ht).2.1
    apply ContDiffAt.prodMk
    · exact contDiffAt_pi.mpr fun i => (he i t ht).2.2.1
    refine contDiffAt_pi.mpr fun j => ?_
    unfold lerp
    fun_prop

def tests (s : Model A B) := ∀ i, check i s ≠ 0

theorem near_tests (hs : Good s) (ht : tests s) : ∀ᶠ a in 𝓝 s, tests a :=
  eventually_all.mpr fun i =>
    (analytic_check hs.2.2.1 i).continuousAt.eventually_ne (ht i)

theorem dense_of_witness (hw : tests witness) (hs : Good s) {V : Set (Model A B)}
    (hv : V ∈ 𝓝 s) : ∃ a ∈ V, Good a ∧ tests a := by
  obtain ⟨y,h₀,h₁,h⟩ := deformation hs
  have ha (i : Cell A B ⊕ Row A B) : AnalyticOnNhd ℝ (fun t => check i (y t)) (Icc 0 1) := by
    intro t ht
    exact (((analytic_check (h t ht).1.2.2.1 i).contDiffAt (n := ω)).comp t (h t ht).2).analyticAt
  have hp (i : Cell A B ⊕ Row A B) : ∃ t ∈ Icc (0:ℝ) 1, check i (y t) ≠ 0 :=
    ⟨1,right_mem_Icc.mpr zero_le_one,by rw [h₁]; exact transfer _ hw i⟩
  have hc := (h 0 (left_mem_Icc.mpr zero_le_one)).2.continuousAt
  have hu : y ⁻¹' V ∈ 𝓝 (0:ℝ) := hc (by rwa [h₀])
  obtain ⟨U,hU,ho,hu'⟩ := mem_nhds_iff.mp hu
  have hn : (U ∩ Ioo (0:ℝ) 1).Nonempty := by
    obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ U from
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu')).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨t,ht,ht'⟩
  have hsub : U ∩ Ioo (0:ℝ) 1 ⊆ Icc 0 1 := fun _ ht => Ioo_subset_Icc_self ht.2
  obtain ⟨t,ht,he⟩ := generic_intersection _ _ isPreconnected_Icc ha hp _
    (ho.inter isOpen_Ioo) hsub hn
  exact ⟨y t,hU ht.1,(h t (hsub ht)).1,he.self_of_nhds⟩
end OSG.Visible
