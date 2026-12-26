import OSGFull.HyperplaneBase
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {J X : Type*} [TopologicalSpace X] [FiniteDimensional ℝ V]

theorem rank_lower (z : X → J → V) (a : X) (hc : ∀ j, ContinuousAt (fun x => z x j) a) :
    ∀ᶠ x in 𝓝 a, finrank ℝ (Submodule.span ℝ (Set.range (z a))) ≤
      finrank ℝ (Submodule.span ℝ (Set.range (z x))) := by
  classical
  obtain ⟨κ,j,_,hspan,hli⟩ := exists_linearIndependent' ℝ (z a)
  letI := hli.finite
  letI := Fintype.ofFinite κ
  have hh : ContinuousAt (fun x => z x ∘ j) a := continuousAt_pi.mpr fun i => hc (j i)
  filter_upwards [hh.eventually hli.eventually] with x hx
  rw [← hspan,finrank_span_eq_card hli,← finrank_span_eq_card hx]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range j (z x)))

theorem persists (z : X → J → V) (a : X) (hc : ∀ j, ContinuousAt (fun x => z x j) a)
    (hs : ∀ᶠ x in 𝓝 a, finrank ℝ (Submodule.span ℝ (Set.range (z x))) ≤
      finrank ℝ (Submodule.span ℝ (Set.range (z a))))
    (v : V) (h : ∃ᶠ x in 𝓝 a, v ∈ Submodule.span ℝ (Set.range (z x))) :
    v ∈ Submodule.span ℝ (Set.range (z a)) := by
  let p (x : X) (i : Option J) := i.elim v (z x)
  have hp : ∀ i, ContinuousAt (fun x => p x i) a := by
    rintro (_|i)
    · exact continuousAt_const
    · exact hc i
  obtain ⟨b,hb,hl,hr⟩ := (h.and_eventually ((rank_lower p a hp).and hs)).exists
  have hle : Submodule.span ℝ (Set.range (z a)) ≤ Submodule.span ℝ (Set.range (p a)) := by
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  have hm : Submodule.span ℝ (Set.range (p b)) ≤ Submodule.span ℝ (Set.range (z b)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|j),rfl⟩
    · exact hb
    · exact Submodule.subset_span (Set.mem_range_self j)
  rw [Submodule.eq_of_le_of_finrank_le hle (hl.trans ((Submodule.finrank_mono hm).trans hr))]
  exact Submodule.subset_span ⟨none,rfl⟩

theorem open_dense_stable (r : X → ℕ) (n : ℕ) (hb : ∀ x, r x ≤ n)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, r x ≤ r y) :
    ∃ S : Set X, IsOpen S ∧ Dense S ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, r y ≤ r x := by
  let S := {x | ∀ᶠ y in 𝓝 x, r y = r x}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ∀ᶠ y in 𝓝 x, y ∈ S
    change ∀ᶠ y in 𝓝 x, r y = r x at hx
    filter_upwards [hx,hx.eventually_nhds] with y hy hy'
    change ∀ᶠ z in 𝓝 y, r z = r y
    rwa [hy]
  refine ⟨S,ho,dense_iff_inter_open.mpr ?_,fun x hx => ?_⟩
  · intro U hU hn
    have b : BddAbove (r '' U) := by
      refine ⟨n,?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact hb y
    obtain ⟨a,ha,he⟩ := Nat.sSup_mem (hn.image r) b
    refine ⟨a,ha,?_⟩
    change ∀ᶠ y in 𝓝 a, r y = r a
    filter_upwards [hl a,hU.mem_nhds ha] with y hy hy'
    apply le_antisymm _ hy
    rw [he]
    exact le_csSup b (Set.mem_image_of_mem r hy')
  · exact (show ∀ᶠ y in 𝓝 x, r y = r x from hx).mono fun _ hy => hy.le

theorem simultaneous [Fintype I] (p : I → X → Prop)
    (h : ∀ i, ∃ S : Set X, IsOpen S ∧ Dense S ∧ ∀ x ∈ S, p i x) :
    ∃ S : Set X, IsOpen S ∧ Dense S ∧ ∀ x ∈ S, ∀ i, p i x := by
  classical
  suffices ∀ s : Finset I, ∃ S : Set X, IsOpen S ∧ Dense S ∧ ∀ x ∈ S, ∀ i ∈ s, p i x by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Set.univ,isOpen_univ,dense_univ,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨S,ho,hd,hp⟩ := ih
    obtain ⟨T,ho',hd',hp'⟩ := h i
    refine ⟨S ∩ T,ho.inter ho',hd.inter_of_isOpen_left hd' ho,?_⟩
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hp' x hx.2
    · exact hp x hx.1 j hj

end OSG.Hyperplane
