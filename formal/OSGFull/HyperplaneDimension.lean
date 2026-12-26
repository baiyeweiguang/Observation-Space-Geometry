import OSGFull.HyperplaneQuotient
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V]

theorem slice_dim (W : Submodule ℝ V) (x : Form V) (u : V) (hu : u ∈ W) (hx : x u = 1) :
    finrank ℝ (slice W x) = finrank ℝ W - 1 := by
  have htop : W ⊔ LinearMap.ker x.toLinearMap = ⊤ := by
    apply top_unique
    intro v _
    apply Submodule.mem_sup.mpr
    refine ⟨x v • u,W.smul_mem _ hu,v - x v • u,?_,by abel⟩
    change x (v - x v • u) = 0
    simp [hx]
  have hr : LinearMap.range x.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨t • u,?_⟩
    change x (t • u) = t
    simp [hx]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker x.toLinearMap)
  have h₂ := x.toLinearMap.finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self] at h₂
  rw [htop,finrank_top] at h₁
  unfold slice
  omega

variable [Fintype I]

def total (W : I → Submodule ℝ V) : ((i : I) → W i) →ₗ[ℝ] V where
  toFun v := ∑ i, (v i : V)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' t v := by simp [Finset.smul_sum]

omit [FiniteDimensional ℝ V] in
theorem total_range (W : I → Submodule ℝ V) :
    LinearMap.range (total W) = ⨆ i, W i := by
  classical
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact Submodule.sum_mem _ fun i _ => (le_iSup W i) (v i).property
  · apply iSup_le
    intro i v hv
    refine ⟨Pi.single i ⟨v,hv⟩,?_⟩
    change ∑ j, (((Pi.single i ⟨v,hv⟩ : (k : I) → W k) j) : V) = v
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne hj]

theorem price_dim (U : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ U i) (hx : ∀ i, x (u i) = 1) (f : I → I) :
    price U f = finrank ℝ ((i : I) → slice (group U f i) x) := by
  rw [finrank_pi_fintype,price]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    exact (slice_dim _ x (u i) (le_group U f i (hu i)) (hx i)).symm
  · have hbot := inactive U f j (not_exists.mp h)
    rw [hbot,slice,bot_inf_eq]
    simp

theorem upper (U : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ U i) (hx : ∀ i, x (u i) = 1) (f : I → I) :
    finrank ℝ (slices U x) ≤ price U f := by
  apply (Submodule.finrank_mono (slices_group_le U x f)).trans
  rw [price_dim U x u hu hx f,slices,← total_range]
  exact LinearMap.finrank_range_le _

theorem tight (U : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ U i) (hx : ∀ i, x (u i) = 1) (f : I → I)
    (he : slices (group U f) x = slices U x)
    (hd : ∀ v : I → V, (∀ i, v i ∈ slice (group U f i) x) → (∑ i, v i = 0) →
      ∀ i, v i = 0) :
    price U f = finrank ℝ (slices U x) := by
  rw [price_dim U x u hu hx f,← he,slices,← total_range]
  symm
  apply LinearMap.finrank_range_of_inj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  exact funext fun i => Subtype.ext (hd (fun j => v j) (fun j => (v j).property) hv i)

end OSG.Hyperplane
