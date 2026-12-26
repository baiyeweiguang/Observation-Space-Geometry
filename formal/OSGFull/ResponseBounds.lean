import OSGFull.ResponsePatch
import OSGFull.DimBoundDecoder
noncomputable section
open Set
namespace OSG.Responses
variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- No regularity of the readout is used in the first clause. No
    regularity of the code or template selector is used in the second. -/
def limits (V : Set X) (cost : X → Space n) : Prop :=
  (∀ d : ℕ, ∀ encode : X → Space d, ContinuousOn encode V →
    ∀ decode : Space d → Space n, (∀ x ∈ V, decode (encode x) = cost x) → n ≤ d) ∧
  (∀ (d : ℕ) (T : Type) [Finite T] (choice : X → T) (encode : X → Space d)
    (D : T → Set (Space d)) (read : T → Space d → Space n),
    (∀ t i, DimBound.Semi (fun p z => p ∈ D t ∧ z = read t p i)) →
    (∀ x ∈ V, encode x ∈ D (choice x) ∧ read (choice x) (encode x) = cost x) → n ≤ d)

theorem realized (g : Space n → Space n) {K : Set (Space n)} (hg : patch g K)
    (obs : Space n → X) (hc : ContinuousOn obs K) (cost : X → Space n)
    (eq : ∀ x ∈ K, cost (obs x) = g x) :
    (∃ U : Set (Space n), IsOpen U ∧ U.Nonempty ∧ U ⊆ cost '' (obs '' K)) ∧
    limits (obs '' K) cost := by
  obtain ⟨U,ho,hu,h,hh,hm,hr⟩ := hg
  have hin : U ⊆ cost '' (obs '' K) :=
    fun y hy => ⟨obs (h y),mem_image_of_mem obs (hm hy),(eq _ (hm hy)).trans (hr _ hy)⟩
  refine ⟨⟨U,ho,hu,hin⟩,?_,?_⟩
  · intro d enc he dec hx
    exact DimBound.continuous_encoder ho hu cost (obs ∘ h) (hc.comp hh hm)
      (fun y hy => mem_image_of_mem obs (hm hy)) (fun y hy => (eq _ (hm hy)).trans (hr _ hy))
      enc he dec hx
  · intro d T _ choice enc D read hs he
    exact DimBound.semialgebraic_decoder ho hu cost hin choice enc D read hs he

theorem common_radius {P : Fin n → ℝ → Prop}
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε → P i s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ positive (n := n) δ, ∀ i, P i (x i) := by
  choose e he hspec using h
  by_cases hn : Nonempty (Fin n)
  · let f : Finset (Fin n) := Finset.univ
    have hf : f.Nonempty := Finset.univ_nonempty
    exact ⟨f.inf' hf e,(Finset.lt_inf'_iff _).mpr fun i _ => he i,fun x hx i =>
      hspec i _ (hx i).1 ((hx i).2.trans_le (Finset.inf'_le e (Finset.mem_univ _)))⟩
  · exact ⟨1,one_pos,fun _ _ i => (hn ⟨i⟩).elim⟩

end OSG.Responses
