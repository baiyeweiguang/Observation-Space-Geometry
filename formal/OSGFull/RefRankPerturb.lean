import OSGFull.RefRankLimit
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem row_rank_limit {I J : Type} [Fintype I] [Fintype J]
    {M : ℝ → Matrix I J ℝ} {B : Matrix I J ℝ}
    (ht : ∀ i j, Tendsto (fun t => M t i j) (𝓝[≠] 0) (𝓝 (B i j)))
    (h : Surjective B.mulVec) :
    ∀ᶠ t in 𝓝[≠] 0, (M t).rank = Fintype.card I := by
  have he (A : Matrix I J ℝ) : A.rank = Fintype.card I ↔ LinearIndependent ℝ Aᵀ.col := by
    rw [← Matrix.mulVec_injective_iff,injective_iff_rank,Matrix.rank_transpose]
  have hc : Tendsto (fun t => (M t)ᵀ.col) (𝓝[≠] 0) (𝓝 Bᵀ.col) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j
  exact (hc.eventually ((he _).mp ((surjective_iff_rank _).mp h)).eventually).mono
    fun _ hh => (he _).mpr hh

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq P] [DecidableEq K]
  {s : Scene K P} {z : Params K → Points P} {F : Params K → ℝ}

theorem Profile.saturated (h : Profile s z F) (hs : visible s) (i : K)
    (hS : Surjective (side (fun j : ↥({i}ᶜ : Finset K) => j.val)
      (orientation s) (sight s)).mulVec) {r : PairData P}
    (hr : Surjective (augmentedAt s i r).mulVec) :
    ∃ᶠ x in 𝓝 0, (mixedLeft s x (z x) i).rank = 3 * Fintype.card P := by
  obtain ⟨u,hu⟩ := h.realize hs i hS hr
  have ht : Tendsto (along 0 u) (𝓝[≠] 0) (𝓝 0) := by
    have hv := (along_rate 0 u).continuousAt.tendsto
    rw [along_zero] at hv
    exact hv.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun t => (along 0 u t,z (along 0 u t))) (𝓝[≠] 0) (𝓝 (0,initial s)) := by
    rw [← h.origin]
    exact ht.prodMk_nhds (h.smooth.continuousAt.tendsto.comp ht)
  have hn := row_rank_limit (M := normalized s u z i) (normalized_limit hs hg hu) hr
  apply ht.frequently
  apply hn.frequently.mono
  intro t hv
  have hh := Matrix.rank_mul_le_right (weights s u z i t)
    (mixedLeft s (along 0 u t) (z (along 0 u t)) i)
  have he : (mixedLeft s (along 0 u t) (z (along 0 u t)) i).rank = Fintype.card (P × Axis) :=
    le_antisymm (Matrix.rank_le_card_height _) (hv.symm.trans_le hh)
  simpa [Axis,mul_comm] using he

/-- A displacement of the singleton camera alone suffices.  The other
    views retain the measured data throughout the perturbation. -/
theorem perturb (hK : 3 ≤ Fintype.card K) (hP : Fintype.card P ≤ 2) :
    Generic (fun s : Scene K P => visible s → Exact (orientation s) (sight s) → ∀ i : K,
      Surjective (side (fun j : ↥({i}ᶜ : Finset K) => j.val) (orientation s) (sight s)).mulVec ∧
      ∃ z, Profile s z (profile s) ∧
        ∃ᶠ x in 𝓝 0, (mixedLeft s x (z x) i).rank = 3 * Fintype.card P) := by
  apply (generic_extra hP).mono
  intro s hx hs he i
  have hA : 2 ≤ ({i}ᶜ : Finset K).card := by
    rw [Finset.card_compl,Finset.card_singleton]
    omega
  have hS := hx.2 ⟨_,hA⟩
  obtain ⟨r,hr⟩ := hx.1 i
  obtain ⟨z,hz⟩ := has_profile hs he
  exact ⟨hS,z,hz,hz.saturated hs i hS hr⟩

end OSG.RefRank
