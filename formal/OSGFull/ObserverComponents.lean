import OSGFull.ObserverMasks
open Module Set Relation
noncomputable section
namespace OSG.Masks
variable {I K : Type} (S : I → Set K)

def incident (x : K) := ∃ i, x ∈ S i
def active (q : Component S) := ∃ x, label S x = q ∧ incident S x

theorem isolated {x y : K} (h : EqvGen (joined S) x y) (hx : ¬incident S x) : x = y := by
  suffices he : x = y ∨ (incident S x ∧ incident S y) from
    he.resolve_right fun h' => hx h'.1
  clear hx
  induction h with
  | rel a b h =>
    obtain ⟨i,ha,hb⟩ := h
    exact Or.inr ⟨⟨i,ha⟩,⟨i,hb⟩⟩
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans a b c _ _ ab bc =>
    rcases ab with rfl|h
    · exact bc
    rcases bc with rfl|g
    · exact Or.inr h
    exact Or.inr ⟨h.1,g.2⟩

theorem inactive :
    Nat.card {x // ¬incident S x} = Nat.card {q // ¬active S q} := by
  let f : {x // ¬incident S x} → {q // ¬active S q} := fun x =>
    ⟨label S x.val,by
      rintro ⟨y,hy,hi⟩
      have h := isolated S (Quotient.exact hy.symm) x.property
      exact x.property (h.symm ▸ hi)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    exact Subtype.ext (isolated S (Quotient.exact (congrArg Subtype.val h)) x.property)
  · rintro ⟨q,hq⟩
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact ⟨⟨x,fun h => hq ⟨x,rfl,h⟩⟩,rfl⟩

def vertexCount := Nat.card {x // incident S x}
def componentCount := Nat.card {q // active S q}

theorem incident_rank [Fintype K] :
    finrank ℝ (total S) = 3*(vertexCount S - componentCount S) := by
  classical
  letI := Fintype.ofFinite (Component S)
  rw [dimension,vertexCount,componentCount]
  have h := inactive S
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl] at h
  simp only [Nat.card_eq_fintype_card]
  have ha := Fintype.card_subtype_le (incident S)
  have hb := Fintype.card_subtype_le (active S)
  omega
end OSG.Masks
