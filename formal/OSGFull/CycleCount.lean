import OSGFull.CycleMatrix
open Matrix ObsGeom Module Relation
noncomputable section
namespace OSG.Cycle

variable {I J E : Type} (camera : E → I) (point : E → J)

def joined (a b : I ⊕ J) : Prop := ∃ e, a = .inl (camera e) ∧ b = .inr (point e)
abbrev Component := Quotient (EqvGen.setoid (joined camera point))
def label (a : I ⊕ J) : Component camera point := Quotient.mk _ a

def shift : (Component camera point → ℝ) →ₗ[ℝ] (I → ℝ) × (J → ℝ) where
  toFun f := (fun i => f (label camera point (.inl i)),fun j => f (label camera point (.inr j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective : Function.Injective (shift camera point) := by
  intro f g h
  funext q
  induction q using Quotient.inductionOn with
  | _ a =>
    cases a with
    | inl i => exact congrFun (congrArg Prod.fst h) i
    | inr j => exact congrFun (congrArg Prod.snd h) j

theorem connected (x : (I → ℝ) × (J → ℝ))
    (hx : x ∈ LinearMap.ker (difference camera point)) {a b : I ⊕ J}
    (hab : EqvGen (joined camera point) a b) :
    Sum.elim x.1 x.2 a = Sum.elim x.1 x.2 b := by
  induction hab with
  | rel _ _ h =>
    obtain ⟨e,rfl,rfl⟩ := h
    exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) e)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem component_kernel :
    LinearMap.ker (difference camera point) = LinearMap.range (shift camera point) := by
  ext x
  constructor
  · intro hx
    exact ⟨Quotient.lift (Sum.elim x.1 x.2) (fun _ _ h => connected camera point x hx h), rfl⟩
  · rintro ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    have he : label camera point (.inl (camera e)) = label camera point (.inr (point e)) :=
      Quotient.sound (EqvGen.rel _ _ ⟨e,rfl,rfl⟩)
    exact sub_eq_zero.mpr (congrArg f he.symm)

/-- The number of cycle rows β satisfies β + m + n = q + c, with isolated vertices included. -/
theorem count_formula [Fintype I] [Fintype J] [Fintype E] :
    count camera point + Fintype.card I + Fintype.card J =
      Fintype.card E + Nat.card (Component camera point) := by
  classical
  letI := Fintype.ofFinite (Component camera point)
  have h := (difference camera point).finrank_range_add_finrank_ker
  rw [component_kernel,LinearMap.finrank_range_of_inj (injective camera point),
    finrank_prod,finrank_pi,finrank_pi,finrank_pi] at h
  have ht := (LinearMap.range (difference camera point)).finrank_quotient_add_finrank
  rw [finrank_pi] at ht
  rw [Nat.card_eq_fintype_card,count]
  omega

end OSG.Cycle
