import OSGFull.HyperplaneGenerators
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [Fintype I]

theorem perturb_sum (G : I → Submodule ℝ V) (x : Form V) (u v : I → V)
    (hu : ∀ i, u i ∈ G i ∨ G i = ⊥) (hx : ∀ i, x (u i) = 1)
    (hv : ∀ i, v i ∈ slice (G i) x) (hs : ∑ i, v i = 0)
    (l : Form V) (t : ℝ) (ht : t ≠ 0) :
    ∑ i, (l (u i) • v i - l (v i) • u i) ∈ generated G (x + t • l) := by
  let w := fun i => l (u i) • v i - l (v i) • u i
  apply ((generated G (x + t • l)).smul_mem_iff ht).mp
  change t • ∑ i, w i ∈ _
  have he : t • ∑ i, w i = ∑ i, (v i + t • w i) := by
    rw [Finset.sum_add_distrib,hs,zero_add,Finset.smul_sum]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  have hvi : v i ∈ G i := (hv i).1
  rcases hu i with hi | hi
  · have hz : x (v i) = 0 := (hv i).2
    have h := generated_mem G (x + t • l) i hi hvi
    change (x (u i) + t * l (u i)) • v i - (x (v i) + t * l (v i)) • u i ∈ _ at h
    rwa [hx,hz,zero_add,add_smul,one_smul,mul_smul,mul_smul,add_sub_assoc,← smul_sub] at h
  · rw [hi,Submodule.mem_bot] at hvi
    simp [w,hvi]

variable [FiniteDimensional ℝ V]

theorem perturb (G : I → Submodule ℝ V) (x : Form V) (u v : I → V)
    (hu : ∀ i, u i ∈ G i ∨ G i = ⊥) (hx : ∀ i, x (u i) = 1)
    (hv : ∀ i, v i ∈ slice (G i) x) (hs : ∑ i, v i = 0)
    (hr : Stable G x) (l : Form V) :
    ∑ i, l (v i) • u i ∈ slices G x := by
  have hw : ∑ i, (l (u i) • v i - l (v i) • u i) ∈ slices G x := by
    apply generated_le G x
    apply persists (generator G) x (fun j => (generator_cont G j).continuousAt) hr
    intro hn
    obtain ⟨t,ht,h⟩ := near_form x l hn
    exact h (perturb_sum G x u v hu hx hv hs l t ht)
  rw [Finset.sum_sub_distrib] at hw
  have hm : ∑ i, l (u i) • v i ∈ slices G x :=
    Submodule.sum_mem _ fun i _ => (slices G x).smul_mem _ (le_slices G x i (hv i))
  simpa using (slices G x).sub_mem hm hw

theorem weighted (G : I → Submodule ℝ V) (x : Form V) (u v : I → V)
    (hu : ∀ i, u i ∈ G i ∨ G i = ⊥) (hx : ∀ i, x (u i) = 1)
    (hv : ∀ i, v i ∈ slice (G i) x) (hs : ∑ i, v i = 0)
    (hr : Stable G x) (z : V →ₗ[ℝ] ℝ) (hz : slices G x ≤ LinearMap.ker z) :
    ∑ i, z (u i) • v i = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  have h := hz (perturb G x u v hu hx hv hs hr l.toContinuousLinearMap)
  change z (∑ i, l (v i) • u i) = 0 at h
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using h

end OSG.Hyperplane
