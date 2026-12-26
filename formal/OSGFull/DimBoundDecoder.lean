import OSGFull.DimBoundRank
import OSGFull.DimBoundSigns
open Set
noncomputable section
namespace OSG.DimBound
variable {P d : ℕ} {T : Type} [Finite T]

/-- A finite menu of scalar semialgebraic graphs, evaluated once at each
of P test poses. Each graph may be partial. The parameters, and even the
selected template, may be assigned without any regularity assumption. -/
theorem finite_templates {U : Set (Space P)} (ho : IsOpen U) (hu : U.Nonempty)
    (graph : T → Fin P → Space d → ℝ → Prop)
    (hs : ∀ t i, Semi (graph t i))
    (cover : ∀ y ∈ U, ∃ t p, ∀ i z, graph t i p z ↔ z=y i) : P ≤ d := by
  classical
  letI := Fintype.ofFinite T
  choose coeff spec using fun (t : T) (i : Fin P) => (hs t i).isolated
  let B := Finset.univ.biUnion fun t => Finset.univ.biUnion (coeff t)
  let R := Algebra.adjoin ℚ (↑B : Set ℝ)
  haveI : Countable R := adjoin_countable ℚ _ B.finite_toSet
  obtain ⟨y,hy,hi,he⟩ := independent_patch R ho hu
  obtain ⟨t,p,hp⟩ := cover y hy
  let S := Algebra.adjoin R (range p)
  have hc (i : Fin P) (c : ℝ) (h : c ∈ coeff t i) : c ∈ range (algebraMap S ℝ) := by
    have hb : c ∈ B := Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩⟩
    let r : R := ⟨c,Algebra.subset_adjoin hb⟩
    exact ⟨⟨c,S.algebraMap_mem r⟩,rfl⟩
  have hq (i : Fin d) : p i ∈ range (algebraMap S ℝ) :=
    ⟨⟨p i,Algebra.subset_adjoin (mem_range_self i)⟩,rfl⟩
  exact rank_bound R y hi he p fun i =>
    spec t i S (hc i) p hq _ ((hp i _).mpr rfl) (fun z => (hp i z).mp)

/-- Decoding the exact responses on a domain whose image contains a nonempty
open patch forces at least P parameters. The code map is arbitrary. -/
theorem semialgebraic_decoder {X : Type*} {V : Set X} {U : Set (Space P)}
    (ho : IsOpen U) (hu : U.Nonempty) (response : X → Space P)
    (hU : U ⊆ response '' V) (choice : X → T) (encode : X → Space d)
    (domain : T → Set (Space d)) (decode : T → Space d → Space P)
    (hs : ∀ t i, Semi (fun p z => p ∈ domain t ∧ z = decode t p i))
    (he : ∀ x ∈ V, encode x ∈ domain (choice x) ∧ decode (choice x) (encode x) = response x) :
    P ≤ d := by
  refine finite_templates ho hu _ hs (fun y hy => ?_)
  obtain ⟨x,hx,rfl⟩ := hU hy
  obtain ⟨h₁,h₂⟩ := he x hx
  exact ⟨choice x,encode x,fun i z => by simp only [h₁,h₂,true_and]⟩

end OSG.DimBound
