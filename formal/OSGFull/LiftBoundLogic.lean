import OSGFull.LiftBoundLift
open Set Polynomial
noncomputable section
namespace OSG.LiftBound
variable {R : Type} [CommRing R]

/-- Truth is preserved on paths where a finite set of coefficients
keep their zero status. The ring is arbitrary and may contain parameters. -/
def Tame (F : (R →+* ℝ) → Prop) :=
  Guarded (fun e => ∀ s t, F (e s) ↔ F (e t))

variable {F G : (R →+* ℝ) → Prop}

theorem Tame.congr (h : Tame F) (he : ∀ e, F e ↔ G e) : Tame G :=
  Guarded.imp h fun _ _ hs s t => by rw [← he,← he];exact hs s t

theorem Tame.conj (h : Tame F) (g : Tame G) : Tame (fun e => F e ∧ G e) :=
  Guarded.imp (Guarded.and h g) fun _ _ hs s t => and_congr (hs.1 s t) (hs.2 s t)

theorem Tame.impl (h : Tame F) (g : Tame G) : Tame (fun e => F e → G e) :=
  Guarded.imp (Guarded.and h g) fun _ _ hs s t => imp_congr (hs.1 s t) (hs.2 s t)

theorem Tame.neg (h : Tame F) : Tame (fun e => ¬F e) :=
  Guarded.imp h fun _ _ hs s t => not_congr (hs s t)

theorem Tame.all {α : Type} [Fintype α] (F : α → (R →+* ℝ) → Prop)
    (h : ∀ i, Tame (F i)) : Tame (fun e => ∀ i, F i e) := by
  apply (Guarded.all Finset.univ (fun i e => ∀ s t, F i (e s) ↔ F i (e t)) (fun i _ => h i)).imp
  exact fun _ _ hs s t => forall_congr' (fun i => hs i (Finset.mem_univ _) s t)

theorem tame_eq (p : R) : Tame (fun e => e p=0) :=
  (Guarded.basic p).imp fun _ _ h s t => ⟨h s t,h t s⟩

theorem tame_lt (p q : R) : Tame (fun e => e p < e q) := by
  apply (Guarded.basic (p-q)).imp
  intro e he h s t
  have l (s t) (hs : e s p < e s q) : e t p < e t q := by
    have hh : e s (p-q) < 0 := by rw [map_sub];exact sub_neg.mpr hs
    have ht : e t (p-q) < 0 := h.lt (he _) s t hh
    rw [map_sub] at ht
    exact sub_neg.mp ht
  exact ⟨l s t,l t s⟩

theorem tame_le (p q : R) : Tame (fun e => e p ≤ e q) :=
  (tame_lt q p).neg.congr (fun _ => not_lt)

abbrev extend (e : R →+* ℝ) (x : ℝ) := eval₂RingHom e x

theorem extend_val (e : R →+* ℝ) (x : ℝ) (p : R[X]) : extend e x p = (p.map e).eval x :=
  by rw [eval_map];rfl

theorem extend_comp (e : R →+* ℝ) (x : ℝ) : (extend e x).comp C = e := by
  ext a
  exact eval₂_C e x

theorem extend_X (e : R →+* ℝ) (x : ℝ) : extend e x X = x := eval₂_X e x

theorem tame_ex (H : (R →+* ℝ) → ℝ → Prop)
    (h : Tame (fun f : R[X] →+* ℝ => H (f.comp C) (f X))) :
    Tame (fun e => ∃ x, H e x) := by
  obtain ⟨S,hS⟩ := h
  apply (lift_scalar S).imp
  intro e he h
  have l (s t) (hs : ∃ x, H (e s) x) : ∃ x, H (e t) x := by
    obtain ⟨a,ha⟩ := hs
    obtain ⟨x,hx,rfl,hf⟩ := h s a
    let f := fun w => extend (e w) (x w)
    have hr : Regular f := by
      intro p
      simp only [f,extend_val]
      exact (value_cont he p).at_curve hx
    have hg : Fixed f S := by
      intro p hp
      simp only [f,extend_val]
      exact hf p hp
    have ht := hS f hr hg s t
    simp only [f,extend_comp,extend_X] at ht
    exact ⟨x t,ht.mp ha⟩
  exact fun s t => ⟨l s t,l t s⟩

theorem tame_all (H : (R →+* ℝ) → ℝ → Prop)
    (h : Tame (fun f : R[X] →+* ℝ => H (f.comp C) (f X))) :
    Tame (fun e => ∀ x, H e x) :=
  (tame_ex (fun e x => ¬ H e x) h.neg).neg.congr (by simp)

theorem tame_vector {α : Type} [Fintype α] (H : (R →+* ℝ) → (α → ℝ) → Prop)
    (h : ∀ (A : Type) [CommRing A] (φ : R →+* A) (z : α → A),
      Tame (fun f => H (f.comp φ) (fun i => f (z i)))) :
    Tame (fun e => ∀ x, H e x) := by
  classical
  suffices hh : ∀ (T : Finset α) (A : Type) [CommRing A] (φ : R →+* A) (z : α → A),
      Tame (fun f => ∀ x : α → ℝ, H (f.comp φ) (fun i => if i ∈ T then x i else f (z i))) by
    simpa using hh Finset.univ R (RingHom.id R) 0
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro A _ φ z
    simpa using h A φ z
  | @insert a T ha ih =>
    intro A _ φ z
    let H' (f : A →+* ℝ) (w : ℝ) := ∀ x : α → ℝ, H (f.comp φ)
      (fun i => if i ∈ T then x i else if i=a then w else f (z i))
    have h' : Tame (fun f => ∀ w, H' f w) := by
      apply tame_all
      have hi := ih A[X] (C.comp φ) (fun i => if i=a then X else C (z i))
      apply hi.congr
      intro f
      unfold H'
      apply forall_congr'
      intro x
      change H (f.comp (C.comp φ)) _ ↔ H (f.comp (C.comp φ)) _
      apply iff_of_eq;apply congrArg (H (f.comp (C.comp φ)))
      funext i
      by_cases hi : i=a <;> simp [hi]
    apply h'.congr
    intro f
    constructor
    · intro h₀ x
      convert h₀ (x a) x using 2
      rename_i i
      by_cases hi : i=a <;> simp [hi,ha]
    · intro h₀ w x
      convert h₀ (Function.update x a w) using 2
      rename_i i
      by_cases hi : i=a
      · subst i;simp [ha]
      · simp [hi]

end OSG.LiftBound
