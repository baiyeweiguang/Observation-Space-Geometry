import OSGFull.HyperplaneBase
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


theorem representatives {J : Type*} (q : I → J) :
    ∃ f : I → I, (∀ i, q (f i) = q i) ∧ ∀ i j, q i = q j → f i = f j := by
  let s (j : Set.range q) := j.property.choose
  refine ⟨fun i => s ⟨q i,i,rfl⟩,?_,?_⟩
  · exact fun i => (show q i ∈ Set.range q from ⟨i,rfl⟩).choose_spec
  · exact fun i j h => congrArg s (Subtype.ext h)

theorem inactive (U : I → Submodule ℝ V) (f : I → I) (j : I)
    (hj : ∀ i, f i ≠ j) : group U f j = ⊥ := by
  apply le_bot_iff.mp
  apply iSup_le
  intro i
  exact False.elim (hj i.val i.property)

theorem group_quotient (U : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ U i) (hx : ∀ i, x (u i) = 1)
    (f : I → I) (hf : ∀ i, (slices U x).mkQ (u (f i)) = (slices U x).mkQ (u i)) :
    slices (group U f) x = slices U x := by
  let W := slices U x
  apply le_antisymm _ (slices_group_le U x f)
  apply iSup_le
  intro j
  have he : group U f j ≤ LinearMap.ker (W.mkQ - x.toLinearMap.smulRight (W.mkQ (u j))) := by
    apply iSup_le
    rintro ⟨i,hi⟩ v hv
    have h : v - x v • u i ∈ W := by
      apply le_slices U x i
      refine ⟨(U i).sub_mem hv ((U i).smul_mem _ (hu i)),?_⟩
      change x (v - x v • u i) = 0
      simp [hx]
    have hh : W.mkQ (v - x v • u i) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr h
    rw [map_sub,map_smul] at hh
    change W.mkQ v - x v • W.mkQ (u j) = 0
    rw [← hi]
    exact (congrArg (fun z => W.mkQ v - x v • z) (hf i)).trans hh
  intro v hv
  have hz := he hv.1
  have hv' : x v = 0 := hv.2
  change W.mkQ v - x v • W.mkQ (u j) = 0 at hz
  rw [hv',zero_smul,sub_zero] at hz
  exact (Submodule.Quotient.mk_eq_zero W).mp hz

theorem good_group (U : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ U i) (hx : ∀ i, x (u i) = 1) :
    ∃ f : I → I, slices (group U f) x = slices U x ∧
      (∀ i, u i ∈ group U f i ∨ group U f i = ⊥) ∧
      ∀ i j, group U f i ≠ ⊥ → group U f j ≠ ⊥ → i ≠ j →
        (slices (group U f) x).mkQ (u i) ≠ (slices (group U f) x).mkQ (u j) := by
  let q (i : I) := (slices U x).mkQ (u i)
  obtain ⟨f,hf,hc⟩ := representatives q
  have ha : ∀ j, group U f j ≠ ⊥ → f j = j := by
    intro j hj
    by_contra hn
    apply hj
    apply inactive
    rintro i rfl
    exact hn (hc _ _ (hf i))
  have he := group_quotient U x u hu hx f hf
  refine ⟨f,he,?_,?_⟩
  · intro i
    by_cases h : group U f i = ⊥
    · exact Or.inr h
    · have hle := le_group U f i
      rw [ha i h] at hle
      exact Or.inl (hle (hu i))
  · intro i j hi hj hij
    rw [he]
    exact fun h => hij ((ha i hi).symm.trans ((hc i j h).trans (ha j hj)))

theorem annihilator (G : I → Submodule ℝ V) (x : Form V) (u v : V)
    (hv : x v = 1) (hne : (slices G x).mkQ u ≠ (slices G x).mkQ v)
    (hu : x u = 1) :
    ∃ z : V →ₗ[ℝ] ℝ, slices G x ≤ LinearMap.ker z ∧ z u ≠ 0 ∧ z v = 0 := by
  let q := (slices G x).mkQ
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℝ
    (q u - q v)).mp (sub_ne_zero.mpr hne))
  rw [map_sub] at hl
  refine ⟨l.comp q - l (q v) • x.toLinearMap,?_,?_,?_⟩
  · intro w hw
    have hz : q w = 0 := (Submodule.Quotient.mk_eq_zero (slices G x)).mpr hw
    have hk : slices G x ≤ LinearMap.ker x.toLinearMap :=
      iSup_le fun _ => inf_le_right
    have hw' : x w = 0 := hk hw
    change l (q w) - l (q v) * x w = 0
    rw [hz,map_zero,hw',mul_zero,sub_zero]
  · change l (q u) - l (q v) * x u ≠ 0
    rwa [hu,mul_one]
  · change l (q v) - l (q v) * x v = 0
    rw [hv,mul_one,sub_self]

end OSG.Hyperplane
