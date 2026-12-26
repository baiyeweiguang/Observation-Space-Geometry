import OSGFull.HyperplaneRank
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


def generator (G : I → Submodule ℝ V) (x : Form V)
    (j : Σ i, G i × G i) : V :=
  x j.2.1 • (j.2.2 : V) - x j.2.2 • (j.2.1 : V)

def generated (G : I → Submodule ℝ V) (x : Form V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (generator G x))

def Stable (G : I → Submodule ℝ V) (x : Form V) : Prop :=
  ∀ᶠ y in 𝓝 x, finrank ℝ (generated G y) ≤ finrank ℝ (generated G x)

theorem generator_cont (G : I → Submodule ℝ V) (j : Σ i, G i × G i) :
    Continuous (fun x : Form V => generator G x j) := by
  unfold generator
  fun_prop

theorem generated_le (G : I → Submodule ℝ V) (x : Form V) :
    generated G x ≤ slices G x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,u,v⟩,rfl⟩
  apply le_slices G x i
  refine ⟨(G i).sub_mem ((G i).smul_mem _ v.property) ((G i).smul_mem _ u.property),?_⟩
  change x (x u • (v : V) - x v • (u : V)) = 0
  simp [mul_comm]

theorem generated_mem (G : I → Submodule ℝ V) (x : Form V) (i : I)
    {u v : V} (hu : u ∈ G i) (hv : v ∈ G i) :
    x u • v - x v • u ∈ generated G x :=
  Submodule.subset_span ⟨⟨i,⟨u,hu⟩,⟨v,hv⟩⟩,rfl⟩

theorem near_form (x l : Form V) {S : Set (Form V)} (hs : S ∈ 𝓝 x) :
    ∃ t : ℝ, t ≠ 0 ∧ x + t • l ∈ S := by
  have ht : Tendsto (fun t : ℝ => x + t • l) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℝ => x + t • l) 0 by fun_prop).tendsto
  have h : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), x + t • l ∈ S :=
    (show ∀ᶠ t : ℝ in 𝓝 0, x + t • l ∈ S from ht hs).filter_mono nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin.and h).exists

variable [FiniteDimensional ℝ V]

theorem generic_stable (G : I → Submodule ℝ V) :
    ∃ S : Set (Form V), IsOpen S ∧ Dense S ∧ ∀ x ∈ S, Stable G x :=
  open_dense_stable (fun x => finrank ℝ (generated G x)) (finrank ℝ V)
    (fun x => (generated G x).finrank_le)
    (fun x => rank_lower (generator G) x fun j => (generator_cont G j).continuousAt)

theorem generic_nonzero (W : Submodule ℝ V) (hw : W ≠ ⊥) :
    ∃ S : Set (Form V), IsOpen S ∧ Dense S ∧ ∀ x ∈ S, ∃ v ∈ W, x v = 1 := by
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have hne' := mt (Module.forall_dual_apply_eq_zero_iff ℝ u).mp hne
  obtain ⟨l,hl⟩ := not_forall.mp hne'
  let z : Form V := l.toContinuousLinearMap
  let S := {x : Form V | x u ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (by fun_prop) continuous_const
  refine ⟨S,ho,dense_iff_inter_open.mpr ?_,?_⟩
  · rintro T hT ⟨x,hx⟩
    by_cases h : x u = 0
    · obtain ⟨t,ht,hm⟩ := near_form x z (hT.mem_nhds hx)
      refine ⟨_,hm,?_⟩
      change x u + t * l u ≠ 0
      rw [h,zero_add]
      exact mul_ne_zero ht hl
    · exact ⟨x,hx,h⟩
  · intro x hx
    refine ⟨(x u)⁻¹ • u,W.smul_mem _ hu,?_⟩
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]

theorem generic_both [Fintype I] (U : I → Submodule ℝ V) (hu : ∀ i, U i ≠ ⊥) :
    ∃ Ω : Set (Form V), IsOpen Ω ∧ Dense Ω ∧ ∀ x ∈ Ω, (∀ i, ∃ v ∈ U i, x v = 1) ∧
      ∀ f, Stable (group U f) x := by
  classical
  obtain ⟨S,hs,ds,ps⟩ :=
    simultaneous (fun i (x : Form V) => ∃ v ∈ U i, x v = 1) fun i => generic_nonzero _ (hu i)
  obtain ⟨T,ht,dt,pt⟩ :=
    simultaneous (fun f => Stable (group U f)) fun f => generic_stable (group U f)
  exact ⟨S ∩ T,hs.inter ht,ds.inter_of_isOpen_left dt hs,
    fun x hx => ⟨ps x hx.1,pt x hx.2⟩⟩

end OSG.Hyperplane
