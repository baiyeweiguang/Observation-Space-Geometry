import ObsGeom.QuadraticAtlas
noncomputable section
namespace OSG.Chains
open ObsGeom
variable {E I J : Type} [Fintype E] [DecidableEq I]
def idx (c : E → I) (e : E) :=
  (Fintype.equivFin {x // c x = c e} ⟨e,rfl⟩).val
def link (c : E → I) (e f : E) := c e = c f ∧ idx c e = idx c f + 1

theorem index_at (c : E → I) {e : E} {i : I} (h : c e = i) :
    idx c e = (Fintype.equivFin {x // c x = i} ⟨e,h⟩).val := by subst i; rfl

theorem unique (c : E → I) {e f : E} (h : c e = c f) (he : idx c e = idx c f) : e = f := by
  rw [index_at c h,index_at (e := f) c rfl] at he
  exact congrArg Subtype.val ((Fintype.equivFin {x // c x = c f}).injective (Fin.ext he))

theorem predecessor (c : E → I) (e : E) (h : idx c e ≠ 0) : ∃ f, link c e f := by
  have hlt : idx c e < Fintype.card {x // c x = c e} :=
    (Fintype.equivFin {x // c x = c e} ⟨e,rfl⟩).isLt
  let r : Fin (Fintype.card {x // c x = c e}) := ⟨idx c e - 1,by omega⟩
  let f := (Fintype.equivFin {x // c x = c e}).symm r
  refine ⟨f.val,f.property.symm,?_⟩
  rw [index_at c f.property]
  change _ = ((Fintype.equivFin _ ) f).val + 1
  rw [show (Fintype.equivFin _) f = r from Equiv.apply_symm_apply _ _]
  exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)).symm

theorem to_head (c : E → I) (e : E) :
    ∃ f, c e = c f ∧ idx c f = 0 ∧ Relation.EqvGen (link c) e f := by
  generalize hi : idx c e = k
  induction k generalizing e with
  | zero => exact ⟨e,rfl,hi,.refl _⟩
  | succ k ih =>
    obtain ⟨f,h⟩ := predecessor c e (by omega)
    have hf := h.2
    obtain ⟨g,hg,h0,hr⟩ := ih f (by omega)
    exact ⟨g,h.1.trans hg,h0,.trans _ _ _ (.rel _ _ h) hr⟩

theorem spans (c : E → I) : spansFibre c (link c) := by
  refine ⟨fun _ _ h => h.1,?_⟩
  intro e f hef
  obtain ⟨i,hi,h0,hr⟩ := to_head c e
  obtain ⟨j,hj,h1,hs⟩ := to_head c f
  have eq := unique c (hi.symm.trans (hef.trans hj)) (h0.trans h1.symm)
  subst j
  exact .trans _ _ _ hr (.symm _ _ hs)

def Chain (L : E → E → Prop) :=
  (∀ e f g, L e f → L e g → f = g) ∧ (∀ e f g, L f e → L g e → f = g) ∧
  ∀ e, ¬L e e

theorem degree (c : E → I) : Chain (link c) := by
  refine ⟨fun _ _ _ a b => unique c (a.1.symm.trans b.1)
    (Nat.add_right_cancel (a.2.symm.trans b.2)),fun _ _ _ a b =>
      unique c (a.1.trans b.1.symm) (a.2.trans b.2.symm),?_⟩
  intro e h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) h.2

def edges (L : E → E → Prop) := Nat.card {z : E × E // L z.1 z.2}

theorem edge_count [Fintype I] (c : E → I) (hc : Function.Surjective c) :
    edges (link c) = Fintype.card E - Fintype.card I := by
  let head := fun e => idx c e = 0
  let a := fun e : {e // head e} => c e.val
  have ha : Function.Bijective a := by
    constructor
    · intro e f h
      exact Subtype.ext (unique c h (Eq.trans e.property (Eq.symm f.property)))
    · intro i
      obtain ⟨e,he⟩ := hc i
      obtain ⟨f,hf,hz,_⟩ := to_head c e
      exact ⟨⟨f,hz⟩,hf.symm.trans he⟩
  let b := fun z : {z : E × E // link c z.1 z.2} =>
    (⟨z.val.1,by unfold head; rw [z.property.2]; simp⟩ : {e // ¬head e})
  have hb : Function.Bijective b := by
    constructor
    · rintro ⟨⟨e,f⟩,h⟩ ⟨⟨e',f'⟩,h'⟩ he
      have e0 : e = e' := congrArg Subtype.val he
      subst e'
      exact Subtype.ext (Prod.ext rfl ((degree c).1 e f f' h h'))
    · intro e
      obtain ⟨f,hf⟩ := predecessor c e.val e.property
      exact ⟨⟨(e.val,f),hf⟩,rfl⟩
  classical
  rw [edges,Nat.card_congr (Equiv.ofBijective b hb),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_congr (Equiv.ofBijective a ha)]

theorem quadratic [Fintype I] [Fintype J] [DecidableEq J] (c : E → I) (p : E → J)
    (hc : Function.Surjective c) (hp : Function.Surjective p) :
    ∃ L K : E → E → Prop, Chain L ∧ Chain K ∧ spansFibre c L ∧ spansFibre p K ∧
      edges L + edges K = 2 * Fintype.card E - Fintype.card I - Fintype.card J ∧
      ∀ u v, quadAtlas (fun _ => True) L K u v ↔ calibratedImage c p u v := by
  refine ⟨link c,link p,degree c,degree p,spans c,spans p,?_,
    quadratic_pinhole c p _ _ (spans c) (spans p)⟩
  rw [edge_count c hc,edge_count p hp]
  have := Fintype.card_le_of_surjective c hc
  have := Fintype.card_le_of_surjective p hp
  omega
end OSG.Chains
