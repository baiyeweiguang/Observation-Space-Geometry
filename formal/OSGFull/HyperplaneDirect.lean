import OSGFull.HyperplaneQuotient
import OSGFull.HyperplanePerturb
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [Fintype I] [FiniteDimensional ℝ V]

theorem direct (G : I → Submodule ℝ V) (x : Form V) (u : I → V)
    (hu : ∀ i, u i ∈ G i ∨ G i = ⊥) (hx : ∀ i, x (u i) = 1)
    (hq : ∀ i j, G i ≠ ⊥ → G j ≠ ⊥ → i ≠ j →
      (slices G x).mkQ (u i) ≠ (slices G x).mkQ (u j))
    (hr : Stable G x) (v : I → V) (hv : ∀ i, v i ∈ slice (G i) x)
    (hs : ∑ i, v i = 0) (i : I) : v i = 0 := by
  classical
  by_cases hi : G i = ⊥
  · have h : v i ∈ G i := (hv i).1
    rwa [hi,Submodule.mem_bot] at h
  have hrec : ∀ s : Finset I, i ∉ s → ∀ w : I → V,
      (∀ j, w j ∈ slice (G j) x) → (∑ j, w j = 0) →
      (∀ j, j ≠ i → j ∉ s → w j = 0) → w i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ w _ hsum hzero
      rwa [Fintype.sum_eq_single i (fun j hj => hzero j hj (Finset.notMem_empty _))] at hsum
    | @insert j s _ ih =>
      intro hin w hw hsum hzero
      have hij : i ≠ j := fun e => hin (Finset.mem_insert.mpr (Or.inl e))
      have his : i ∉ s := fun h => hin (Finset.mem_insert.mpr (Or.inr h))
      by_cases hj : G j = ⊥
      · apply ih his w hw hsum
        intro k hk hks
        by_cases hkj : k = j
        · subst k
          have h : w j ∈ G j := (hw j).1
          rwa [hj,Submodule.mem_bot] at h
        · exact hzero k hk (by simp [hkj,hks])
      obtain ⟨z,hz,hzi,hzj⟩ := annihilator G x (u i) (u j) (hx j) (hq i j hi hj hij) (hx i)
      have hsum' := weighted G x u w hu hx hw hsum hr z hz
      have hkill : z (u i) • w i = 0 := by
        apply ih his (fun k => z (u k) • w k) (fun k => Submodule.smul_mem _ _ (hw k)) hsum'
        intro k hk hks
        by_cases hkj : k = j
        · rw [hkj,hzj,zero_smul]
        · rw [hzero k hk (by simp [hkj,hks]),smul_zero]
      exact (smul_eq_zero.mp hkill).resolve_left hzi
  apply hrec (Finset.univ.erase i) (Finset.notMem_erase _ _) v hv hs
  intro j hj hj'
  exact False.elim (hj' (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩))

end OSG.Hyperplane
