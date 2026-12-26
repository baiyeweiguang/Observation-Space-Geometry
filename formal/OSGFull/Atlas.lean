import OSGFull.Scalars
noncomputable section
open Matrix ObsGeom OSG.Chains
namespace OSG.Scalars

variable {E : Type}
abbrev Edge (L : E → E → Prop) := {p : E × E // L p.1 p.2}
abbrev Chart (L K : E → E → Prop) := E ⊕ Edge L ⊕ Edge K
abbrev Row (L K : E → E → Prop) :=
  (Chart L K × Valid) ⊕ (Edge L × (Join ⊕ Pin)) ⊕ (Edge K × (Join ⊕ I))
abbrev Var (L K : E → E → Prop) := (Chart L K × Field) ⊕ E ⊕ E
variable {L K : E → E → Prop}
def atField (p : Chart L K) (i : Field) : Var L K := .inl (p,i)

def eqn (z : Assign (Var L K)) : Row L K → ℝ :=
  let R := fun p : Chart L K => raw (atField p) z
  let rayX := fun e => z (.inr (.inl e))
  let rayY := fun e => z (.inr (.inr e))
  Sum.elim (fun p => valid (R p.1) (aux (atField p.1) z) p.2)
    (Sum.elim (fun p =>
      let g := R (.inr (.inl p.1))
      Sum.elim (joined (R (.inl p.1.1.1)) (R (.inl p.1.1.2)) g) (pinned g) p.2)
    (fun p =>
      let g := R (.inr (.inr p.1))
      let a := p.1.1.1
      let b := p.1.1.2
      Sum.elim (joined (R (.inl a)) (R (.inl b)) g)
        (ray (rayX a) (rayY a) (rayX b) (rayY b) g) p.2))

theorem deg (i : Row L K) : Quad (fun z => eqn z i) := by
  rcases i with ⟨p,i⟩|(⟨e,i|i⟩|⟨e,i|i⟩)
  · exact valid_quad (atField p) i
  · exact join_quad (atField (.inl e.1.1)) (atField (.inl e.1.2))
      (atField (.inr (.inl e))) i
  · exact pin_quad (atField (.inr (.inl e))) i
  · exact join_quad (atField (.inl e.1.1)) (atField (.inl e.1.2))
      (atField (.inr (.inr e))) i
  · exact ray_quad (atField (.inr (.inr e))) _ _ _ _ i

def fill (w : Assign (Chart L K × Field)) (u v : E → ℝ) : Assign (Var L K) :=
  Sum.elim w (Sum.elim u v)

def solved (L K : E → E → Prop) (u v : E → ℝ) :=
  ∃ w : Assign (Chart L K × Field), ∀ i, eqn (fill w u v) i = 0

theorem system (u v : E → ℝ) :
    solved L K u v ↔ quadAtlas (fun _ => True) L K u v := by
  classical
  constructor
  · rintro ⟨w,hw⟩
    let z := fill w u v
    let R := fun p : Chart L K => raw (atField p) z
    have h (p : Chart L K) : qValid (R p) :=
      (valid_iff _).mp ⟨aux (atField p) z,fun i => hw (.inl (p,i))⟩
    refine ⟨fun e => R (.inl e),fun e => h _,fun _ => trivial,?_,?_⟩
    · intro a b hab
      let e : Edge L := ⟨(a,b),hab⟩
      exact ⟨R (.inr (.inl e)),h _,(join_iff _ _ _).mp
        (fun i => hw (.inr (.inl (e,.inl i)))),(pin_iff _).mp
        (fun i => hw (.inr (.inl (e,.inr i))))⟩
    · intro a b hab
      let e : Edge K := ⟨(a,b),hab⟩
      exact ⟨R (.inr (.inr e)),h _,(join_iff _ _ _).mp
        (fun i => hw (.inr (.inr (e,.inl i)))),(ray_iff _ _ _ _ _).mp
        (fun i => hw (.inr (.inr (e,.inr i))))⟩
  · rintro ⟨A,ha,_,hl,hk⟩
    choose B hB using fun e : Edge L => hl _ _ e.2
    choose C hC using fun e : Edge K => hk _ _ e.2
    let R : Chart L K → RawChart := Sum.elim A (Sum.elim B C)
    have hv (p : Chart L K) : ∃ x, ∀ i, valid (R p) x i = 0 := by
      apply (valid_iff _).mpr
      rcases p with e|(e|e)
      · exact ha e
      · exact (hB e).1
      · exact (hC e).1
    choose x hx using hv
    refine ⟨fun p => pack (R p.1) (x p.1) p.2,?_⟩
    rintro (⟨p,i⟩|(⟨e,i|i⟩|⟨e,i|i⟩))
    · exact hx p i
    · exact (join_iff _ _ _).mpr (hB e).2.1 i
    · exact (pin_iff _).mpr (hB e).2.2 i
    · exact (join_iff _ _ _).mpr (hC e).2.1 i
    · exact (ray_iff _ _ _ _ _).mpr (hC e).2.2 i

theorem equation_count [Fintype E] (L K : E → E → Prop) :
    Nat.card (Row L K) = 24 * Fintype.card E + 49 * edges L + 40 * edges K := by
  classical
  simp [Row,Chart,Valid,Join,Pin,IJ,I,edges,Edge,Nat.card_eq_fintype_card]
  ring

abbrev Incident (L : E → E → Prop) (e : E) := {a // L e a} ⊕ {a // L a e}

theorem incident [Fintype E] (L K : E → E → Prop) (hl : Chain L) (hk : Chain K) (e : E) :
    Nat.card (Incident L e ⊕ Incident K e) ≤ 4 := by
  classical
  have h (M : E → E → Prop) (hM : Chain M) : Fintype.card (Incident M e) ≤ 2 := by
    haveI : Subsingleton {a // M e a} := ⟨fun a b => Subtype.ext (hM.1 e _ _ a.2 b.2)⟩
    haveI : Subsingleton {a // M a e} := ⟨fun a b => Subtype.ext (hM.2.1 e _ _ a.2 b.2)⟩
    rw [Fintype.card_sum]
    exact Nat.add_le_add (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  rw [Nat.card_eq_fintype_card,Fintype.card_sum]
  exact Nat.add_le_add (h L hl) (h K hk)

theorem finite_graph {C P : Type} [Fintype E] [Fintype C] [Fintype P] [DecidableEq C]
    [DecidableEq P] (c : E → C) (p : E → P)
    (hc : Function.Surjective c) (hp : Function.Surjective p) :
    ∃ L K : E → E → Prop, Chain L ∧ Chain K ∧ spansFibre c L ∧ spansFibre p K ∧
      edges L + edges K = 2 * Fintype.card E - Fintype.card C - Fintype.card P ∧
      (∀ e, Nat.card (Incident L e ⊕ Incident K e) ≤ 4) ∧
      Nat.card (Row L K) ≤ 113 * Fintype.card E ∧
      (∀ i : Row L K, Quad (fun z => eqn z i)) ∧
      ∀ u v, solved L K u v ↔ calibratedImage c p u v := by
  refine ⟨link c,link p,degree c,degree p,spans c,spans p,?_,incident _ _ (degree c) (degree p),?_,deg,fun u v =>
    (system _ _).trans (quadratic_pinhole c p _ _ (spans c) (spans p) u v)⟩
  · rw [edge_count c hc,edge_count p hp]
    have := Fintype.card_le_of_surjective c hc
    have := Fintype.card_le_of_surjective p hp
    omega
  · rw [equation_count,edge_count c hc,edge_count p hp]
    omega
end OSG.Scalars
