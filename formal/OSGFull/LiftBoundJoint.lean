import OSGFull.LiftBoundAlgebraic
open Set OSG.DimBound
noncomputable section
namespace OSG.LiftBound

variable {R : Type} [CommRing R] {P d m : ℕ}

/-- An arbitrary Boolean truth table on the signs of finitely many
polynomials in the input and the entire output vector together. -/
def Joint (G : Space d → Space P → Prop) :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin d ⊕ Fin P) ℝ)
      (rule : (Fin m → Prop) → (Fin m → Prop) → Prop),
    ∀ x y, G x y ↔ rule
      (fun i => MvPolynomial.eval (Sum.elim x y) (p i) = 0)
      (fun i => 0 < MvPolynomial.eval (Sum.elim x y) (p i))

def truth (rule : (Fin m → Prop) → (Fin m → Prop) → Prop) (v : Space m) :=
  rule (fun i => v i=0) (fun i => 0<v i)

theorem tame_truth (rule : (Fin m → Prop) → (Fin m → Prop) → Prop) (z : Fin m → R) :
    Tame (fun e => truth rule (fun i => e (z i))) := by
  have h : Guarded (fun e => ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Flat (fun t => e t (z i))) :=
    Guarded.all _ _ (fun i _ => Guarded.basic (z i))
  apply h.imp
  intro e he hf s t
  have eq : (fun i => e s (z i)=0) = (fun i => e t (z i)=0) := by
    funext i
    have hi := hf i (Finset.mem_univ _)
    exact propext ⟨hi s t,hi t s⟩
  have lt : (fun i => 0<e s (z i)) = (fun i => 0<e t (z i)) := by
    funext i
    have hi := hf i (Finset.mem_univ _)
    exact propext ⟨hi.pos (he _) s t,hi.pos (he _) t s⟩
  unfold truth
  simp only [eq,lt]

theorem tame_unique (p : Fin m → MvPolynomial (Fin d ⊕ Fin P) R)
    (rule : (Fin m → Prop) → (Fin m → Prop) → Prop) (x : Fin d → R) (j : Fin P) :
    Tame (fun e : Polynomial R →+* ℝ =>
      ∀ y : Space P, truth rule (fun i => MvPolynomial.eval₂Hom (e.comp Polynomial.C)
        (Sum.elim (fun k => e (Polynomial.C (x k))) y) (p i)) → y j=e Polynomial.X) := by
  apply tame_vector
  intro A _ φ y
  let z := fun i => MvPolynomial.eval₂Hom (φ.comp Polynomial.C)
    (Sum.elim (fun k => φ (Polynomial.C (x k))) y) (p i)
  apply ((tame_truth rule z).impl (tame_eq (y j - φ Polynomial.X))).congr
  intro e
  have he (i) : e (z i) = MvPolynomial.eval₂Hom ((e.comp φ).comp Polynomial.C)
      (Sum.elim (fun k => (e.comp φ) (Polynomial.C (x k))) (fun k => e (y k))) (p i) := by
    unfold z
    rw [MvPolynomial.map_eval₂Hom]
    apply MvPolynomial.eval₂Hom_congr rfl _ rfl
    funext k
    cases k <;> rfl
  simp only [he,map_sub,sub_eq_zero,RingHom.comp_apply]

theorem Joint.isolated {G : Space d → Space P → Prop} (h : Joint G) :
    ∃ B : Finset ℝ, ∀ (R : Type) [CommRing R] [Algebra R ℝ],
      (∀ c ∈ B, c ∈ range (algebraMap R ℝ)) →
      ∀ x : Space d, (∀ i, x i ∈ range (algebraMap R ℝ)) →
      ∀ y, G x y → (∀ z, G x z → z=y) → ∀ j, IsAlgebraic R (y j) := by
  classical
  obtain ⟨m,p,rule,hp⟩ := h
  refine ⟨Finset.univ.biUnion (fun i => (p i).coeffs),fun A _ _ hc x hx y hy hu j => ?_⟩
  have hr (i : Fin m) : p i ∈ range (MvPolynomial.map (algebraMap A ℝ)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c h =>
      hc c (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  choose q hq using hr
  choose v hv using hx
  let H := fun e : Polynomial A →+* ℝ =>
    ∀ z : Space P, truth rule (fun i => MvPolynomial.eval₂Hom (e.comp Polynomial.C)
      (Sum.elim (fun k => e (Polynomial.C (v k))) z) (q i)) → z j=e Polynomial.X
  have he (a) : H (extend (algebraMap A ℝ) a) ↔ ∀ z, G x z → z j=a := by
    unfold H
    apply forall_congr'
    intro z
    have h (c : A) : extend (algebraMap A ℝ) a (Polynomial.C c) = algebraMap A ℝ c :=
      Polynomial.eval₂_C _ _
    have eq (i) : MvPolynomial.eval₂Hom (algebraMap A ℝ) (Sum.elim x z) (q i) =
        MvPolynomial.eval (Sum.elim x z) (p i) := by
      rw [← hq i,MvPolynomial.eval_map];rfl
    simp only [extend_comp,h,extend_X,hv,truth,eq,hp]
  apply OSG.LiftBound.isolated A H (tame_unique q rule v j) _ ((he _).mpr (fun z h => congrFun (hu z h) j))
  exact fun a h => ((he a).mp h y hy).symm

theorem joint_templates {U : Set (Space P)} (ho : IsOpen U) (hu : U.Nonempty)
    {T : Type} [Finite T] (G : T → Space d → Space P → Prop)
    (hs : ∀ t, Joint (G t))
    (h : ∀ y ∈ U, ∃ t x, G t x y ∧ ∀ z, G t x z → z=y) : P ≤ d := by
  classical
  letI := Fintype.ofFinite T
  choose coeff hc using fun t => (hs t).isolated
  let B := Finset.univ.biUnion coeff
  let A := Algebra.adjoin ℚ (↑B : Set ℝ)
  haveI : Countable A := adjoin_countable ℚ _ B.finite_toSet
  obtain ⟨y,hy,hi,he⟩ := independent_patch A ho hu
  obtain ⟨t,x,hx,hz⟩ := h y hy
  let S := Algebra.adjoin A (range x)
  have hb (c : ℝ) (h : c ∈ coeff t) : c ∈ range (algebraMap S ℝ) := by
    have h' : c ∈ B := Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,h⟩
    let a : A := ⟨c,Algebra.subset_adjoin h'⟩
    exact ⟨⟨c,S.algebraMap_mem a⟩,rfl⟩
  exact rank_bound A y hi he x (hc t S hb x
    (fun i => ⟨⟨x i,Algebra.subset_adjoin (mem_range_self i)⟩,rfl⟩) y hx hz)

/-- No assumption on projected scalar graphs is required. -/
theorem joint_decoder {X : Type*} {V : Set X} {U : Set (Space P)}
    (ho : IsOpen U) (hu : U.Nonempty) (response : X → Space P) (hr : U ⊆ response '' V)
    {T : Type} [Finite T] (choice : X → T) (encode : X → Space d)
    (D : T → Set (Space d)) (decode : T → Space d → Space P)
    (hs : ∀ t, Joint (fun p z => p ∈ D t ∧ z=decode t p))
    (he : ∀ x ∈ V, encode x ∈ D (choice x) ∧ decode (choice x) (encode x) = response x) :
    P ≤ d := by
  apply joint_templates ho hu _ hs
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hr hy
  obtain ⟨h₁,h₂⟩ := he x hx
  exact ⟨choice x,encode x,⟨h₁,h₂.symm⟩,fun _ hz => hz.2.trans h₂⟩

end OSG.LiftBound
