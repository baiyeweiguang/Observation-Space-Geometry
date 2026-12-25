import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Exact observation quotients, restrictions, gluing and compatibility.
These statements do not require differentiability, genericity or a metric. -/
namespace ObsGeom
open Set
section Observability
variable {X U T : Type*}

/-- Observability = a function on the observation image, with no choice of gauge. -/
theorem observable_iff (h : X → U) (f : X → T) :
    (∀ x y, h x = h y → f x = f y) ↔
    ∃ g : Set.range h → T, ∀ x, g ⟨h x, x, rfl⟩ = f x := by
  constructor
  · intro a
    refine ⟨fun u => f (Classical.choose u.property), fun x => ?_⟩
    exact a _ x (Classical.choose_spec (show h x ∈ Set.range h from ⟨x,rfl⟩))
  · rintro ⟨g,hg⟩ x y he
    rw [← hg x, ← hg y]
    exact congrArg g (Subtype.ext he)

/-- Projection followed by optimization changes no attainable cost. -/
theorem cost_range (h : X → U) (cost : U → T) :
    Set.range (cost ∘ h) = cost '' Set.range h := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨h x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
end Observability

section Support
variable {I U : Type*} {V : I → Type*}

/-- Largest set indistinguishable by single-support tests. -/
def hull (r : ∀ i, U → V i) (M : Set U) : Set U :=
  {x | ∀ i, ∃ y ∈ M, r i y = r i x}

theorem hull_extensive (r : ∀ i, U → V i) (M : Set U) : M ⊆ hull r M :=
  fun x hx _ => ⟨x,hx,rfl⟩

theorem hull_mono (r : ∀ i, U → V i) {M T : Set U} (h : M ⊆ T) :
    hull r M ⊆ hull r T := by
  intro x hx i
  obtain ⟨y,hy,he⟩ := hx i
  exact ⟨y,h hy,he⟩

theorem hull_idem (r : ∀ i, U → V i) (M : Set U) :
    hull r (hull r M) = hull r M := by
  refine Set.Subset.antisymm ?_ (hull_extensive r _)
  intro x hx i
  obtain ⟨y,hy,he⟩ := hx i
  obtain ⟨z,hz,hf⟩ := hy i
  exact ⟨z,hz,hf.trans he⟩

/-- If the hull is larger, no choice of predicates with these supports suffices. -/
theorem testable_iff (r : ∀ i, U → V i) (M : Set U) :
    hull r M = M ↔ ∃ P : ∀ i, V i → Prop, ∀ x, x ∈ M ↔ ∀ i, P i (r i x) := by
  constructor
  · intro h
    refine ⟨fun i v => ∃ y ∈ M, r i y = v, fun x => ?_⟩
    exact Iff.of_eq (congrArg (fun S : Set U => x ∈ S) h.symm)
  · rintro ⟨P,h⟩
    refine Set.Subset.antisymm ?_ (hull_extensive r _)
    intro x hx
    rw [h]
    intro i
    obtain ⟨y,hy,he⟩ := hx i
    rw [← he]
    exact (h y).mp hy i
end Support

section Glue
variable {B I : Type*} {V : I → Type*}

/-- Local witness families over a dependent collection of shared variables.
Each admissible family glues iff one can choose mutually agreeing witnesses.
The cover assumption avoids introducing an arbitrary default value. -/
theorem witness_glue (used : B → I → Prop) (cover : ∀ i, ∃ b, used b i)
    (P : B → ((i : I) → V i) → Prop)
    (locality : ∀ b x y, (∀ i, used b i → x i = y i) → P b x → P b y) :
    (∃ x, ∀ b, P b x) ↔ ∃ q : B → (i : I) → V i,
      (∀ b, P b (q b)) ∧ (∀ a b i, used a i → used b i → q a i = q b i) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun _ => x,h,fun _ _ _ _ _ => rfl⟩
  · rintro ⟨q,h,agree⟩
    choose b hb using cover
    exact ⟨fun i => q (b i) i, fun a =>
      locality a _ _ (fun i hi => agree a (b i) i hi (hb i)) (h a)⟩

/-- Transport data are given on all pairs, including path-completed overlaps.
The result quantifies over the choice of transports, even for weak overlaps. -/
theorem transport_iff {G Y : Type*} [Group G] [MulAction G Y]
    (root : B) (used : B → I → Prop) (q : B → I → Y) :
    (∃ g : B → G, ∀ a b i, used a i → used b i → g a • q a i = g b • q b i) ↔
    ∃ t : B → B → G, (∀ a b c, t b c * t a b = t a c) ∧
      (∀ a b i, used a i → used b i → t a b • q a i = q b i) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨fun a b => (g b)⁻¹ * g a, ?_, ?_⟩
    · intro a b c
      simp [mul_assoc]
    · intro a b i ha hb
      simp only [mul_smul, h a b i ha hb, inv_smul_smul]
  · rintro ⟨t,ht,hq⟩
    refine ⟨fun b => t b root, ?_⟩
    intro a b i ha hb
    dsimp only
    rw [← ht a b root, mul_smul, hq a b i ha hb]
end Glue
end ObsGeom
