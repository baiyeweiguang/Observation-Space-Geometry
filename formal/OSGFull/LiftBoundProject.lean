import OSGFull.LiftBoundPoly
open Set Polynomial
noncomputable section
namespace OSG.LiftBound
variable {R : Type} [CommRing R]

def Guarded (H : EvalPath R → Prop) :=
  ∃ S : Finset R, ∀ e, Regular e → Fixed e S → H e

theorem Guarded.basic (c : R) : Guarded (fun e => Flat (fun t => e t c)) :=
  ⟨{c},fun _ _ h => h c (Finset.mem_singleton_self _)⟩

theorem Guarded.and {H G : EvalPath R → Prop} (h : Guarded H) (g : Guarded G) :
    Guarded (fun e => H e ∧ G e) := by
  classical
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT⟩ := g
  exact ⟨S ∪ T,fun e he hf => ⟨hS e he (fun c hc => hf c (Finset.mem_union_left _ hc)),
    hT e he (fun c hc => hf c (Finset.mem_union_right _ hc))⟩⟩

theorem Guarded.imp {H G : EvalPath R → Prop} (h : Guarded H)
    (g : ∀ e, Regular e → H e → G e) : Guarded G := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun e he hf => g e he (hS e he hf)⟩

theorem Guarded.all {α : Type} (S : Finset α) (H : α → EvalPath R → Prop)
    (h : ∀ i ∈ S, Guarded (H i)) : Guarded (fun e => ∀ i ∈ S, H i e) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,fun _ _ _ => by simp⟩
  | @insert a S _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

theorem endpoints (q : R[X]) :
    Guarded (fun e => Flat (fun t => value e q t 0) ∧ Flat (fun t => value e q t 1)) := by
  apply ((Guarded.basic (q.eval 0)).and (Guarded.basic (q.eval 1))).imp
  intro e _ h
  have he (t) (x : R) : value e q t (e t x) = e t (q.eval x) := by
    rw [value,eval_map,eval₂_at_apply]
  have h₀ (t) : value e q t 0 = e t (q.eval 0) := by simpa using he t 0
  have h₁ (t) : value e q t 1 = e t (q.eval 1) := by simpa using he t 1
  simp only [h₀,h₁]
  exact h

theorem const_grid (f : Family) (hf : ∀ t a, f t a ≠ 0) : Grid (nodes f) := by
  let G := {x : Curve | x=(fun _ => 0) ∨ x=(fun _ => 1)}
  have zero (t) : 0 ∈ nodes f t := ⟨⟨le_rfl,zero_le_one⟩,Or.inl rfl⟩
  have one (t) : 1 ∈ nodes f t := ⟨⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl rfl)⟩
  have h (t) (a) (ha : a ∈ nodes f t) : a=0 ∨ a=1 :=
    ha.2.imp_right (fun u => u.resolve_right (hf t a))
  have fin (t) : (nodes f t).Finite :=
    ((finite_singleton (1:ℝ)).insert 0).subset (fun a ha => h t a ha)
  have hs : ∀ x ∈ G, Section (nodes f) x := by
    rintro _ (rfl|rfl)
    · exact ⟨continuous_const,zero⟩
    · exact ⟨continuous_const,one⟩
  have sep : ∀ x ∈ G, ∀ y ∈ G, ∀ t, x t = y t → x=y := by
    rintro _ (rfl|rfl) _ (rfl|rfl) _ e <;> simp_all only [zero_ne_one,one_ne_zero]
  have lift : ∀ t a, a ∈ nodes f t → ∃ x ∈ G, x t = a := by
    intro t a ha
    rcases h t a ha with rfl|rfl
    · exact ⟨fun _ => 0,Or.inl rfl,rfl⟩
    · exact ⟨fun _ => 1,Or.inr rfl,rfl⟩
  have mem := @rigid_of_cover _ fin G hs sep lift
  refine ⟨fin,fun _ _ h => h.1,zero,one,?_,fun {x y} hx hy {t} =>
    sep x (mem hx) y (mem hy) t⟩
  intro t a ha
  obtain ⟨x,hx,e⟩ := lift t a ha
  exact ⟨x,hs x hx,e⟩

def Projected (p q : R[X]) (e : EvalPath R) :=
  (∀ t, p.map (e t)=0) ∨ ((∀ t, p.map (e t)≠0) ∧ Grid (nodes (value e p)) ∧
    Respects (value e q) (nodes (value e p)))

/-- A finite projection theorem. Along any parameter path avoiding changes
of the projected zero tests, all roots move continuously without collisions.
A second polynomial has constant sign at every moving root. -/
theorem project (p q : R[X]) : Guarded (Projected p q) := by
  induction p using WellFounded.induction (measure (fun p : R[X] => p.natDegree)).wf generalizing q with
  | h p ih =>
    by_cases hp : p.natDegree=0
    · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hp
      apply ((Guarded.basic a).and (endpoints q)).imp
      rintro e _ ⟨h,h₀,h₁⟩
      by_cases ha : ∃ t, e t a=0
      · obtain ⟨t,ht⟩ := ha
        exact Or.inl (fun s => by rw [Polynomial.map_C,show e s a=0 from h t s ht,map_zero])
      have hn (t) : e t a ≠ 0 := fun h => ha ⟨t,h⟩
      have hv : ∀ t x, value e (C a) t x ≠ 0 := fun t x => by simpa [value] using hn t
      have hg := const_grid _ hv
      refine Or.inr ⟨fun t => by simpa using hn t,hg,respects_roots hg h₀ h₁ ?_⟩
      exact fun _ _ h t _ _ => False.elim (hv t _ (h t))
    obtain ⟨u,hu,hr⟩ := remainder_test p q hp
    have hel : p.eraseLead.natDegree < p.natDegree := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h|h
      · exact h
      · rw [h,natDegree_zero];omega
    apply ((Guarded.basic p.leadingCoeff).and ((endpoints q).and
      ((ih p.eraseLead hel q).and ((ih _ (natDegree_derivative_lt hp) p).and (ih u hu p))))).imp
    rintro e he ⟨hl,⟨h₀,h₁⟩,her,hd,hs⟩
    by_cases h : ∃ t, e t p.leadingCoeff=0
    · obtain ⟨t,ht⟩ := h
      have hm (s) : p.eraseLead.map (e s) = p.map (e s) := by
        simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,show e s p.leadingCoeff=0 from hl t s ht,map_zero,zero_mul,add_zero] using congrArg (Polynomial.map (e s)) p.eraseLead_add_C_mul_X_pow
      unfold Projected value at her ⊢
      simpa only [hm] using her
    have hn (t) : e t p.leadingCoeff ≠ 0 := fun h' => h ⟨t,h'⟩
    have deg (t) : (p.map (e t)).natDegree ≠ 0 := by
      rw [natDegree_map_of_leadingCoeff_ne_zero (e t) (hn t)]
      exact hp
    have nz (t) : p.map (e t) ≠ 0 := fun e => deg t (by rw [e,natDegree_zero])
    rcases hd with hz|⟨_,gd,rd⟩
    · let t : Time := ⟨0,le_rfl,zero_le_one⟩
      exact False.elim (deg t (natDegree_eq_zero_of_derivative_eq_zero
        (by rw [derivative_map,hz])))
    have gp := roots_grid gd (value_cont he p) (splits_derivative e p) rd (finite_nodes nz)
    refine Or.inr ⟨nz,gp,respects_roots gp h₀ h₁ ?_⟩
    intro x hx hx' t s ht
    have eq (w) : value e q w (x w) = 0 ↔ value e u w (x w) = 0 :=
      hr (e w) (x w) (hn w) (hx' w)
    apply (eq s).mpr
    rcases hs with hz|⟨_,gu,ru⟩
    · rw [value,hz,eval_zero]
    obtain ⟨y,hy,hyt⟩ := gu.lift t (x t)
      ⟨(hx.2 t).1,Or.inr (Or.inr ((eq t).mp ht))⟩
    have hy' (w) : value e p w (y w) = 0 := ru y hy t w
      (show value e p t (y t)=0 by rw [hyt,hx'])
    have ey : y = x := gp.rigid (x := y) ⟨hy.1,fun w =>
      ⟨(hy.2 w).1,Or.inr (Or.inr (hy' w))⟩⟩ hx hyt
    subst y
    rcases (hy.2 s).2 with hz|hz|hz
    · have : x = fun _ => 0 := gu.rigid hy ⟨continuous_const,gu.zero⟩ hz
      apply (eq s).mp
      rw [this] at ht ⊢
      exact h₀ t s ht
    · have : x = fun _ => 1 := gu.rigid hy ⟨continuous_const,gu.one⟩ hz
      apply (eq s).mp
      rw [this] at ht ⊢
      exact h₁ t s ht
    · exact hz

end OSG.LiftBound
