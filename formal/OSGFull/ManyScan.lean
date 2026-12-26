import OSGFull.ManySupport
open Matrix ObsGeom Finset Module
noncomputable section
namespace OSG.Many
variable {I : Type} [DecidableEq I]
open scoped Classical

def scan (v : I → V3) : List I → Finset I × ℕ
  | [] => (∅,0)
  | i::is =>
    let (s,n) := scan v is
    if v i ∈ Submodule.span ℝ (v '' ↑s) then (s,n+1) else (insert i s,n+1)

theorem scan_spec (v : I → V3) (l : List I) :
    (scan v l).2 = l.length ∧ LinearIndepOn ℝ v ↑(scan v l).1 ∧
    Submodule.span ℝ (v '' ↑(scan v l).1) = Submodule.span ℝ (v '' ↑l.toFinset) := by
  induction l with
  | nil => simp [scan,linearIndepOn_empty]
  | cons i l h =>
    obtain ⟨hn,hi,he⟩ := h
    simp only [scan,List.length_cons,List.toFinset_cons,coe_insert,Set.image_insert_eq]
    split
    · rename_i hx
      exact ⟨congrArg Nat.succ hn,hi,by rw [he,Submodule.span_insert_eq_span (he ▸ hx)]⟩
    · rename_i hx
      simp only [coe_insert,Set.image_insert_eq]
      refine ⟨congrArg Nat.succ hn,hi.insert hx,?_⟩
      rw [Submodule.span_insert,Submodule.span_insert,he]

theorem scan_width (v : I → V3) (l : List I) : (scan v l).1.card ≤ 3 := by
  have h := (scan_spec v l).2.1
  unfold LinearIndepOn at h
  have k := h.fintype_card_le_finrank
  simpa [V3,finrank_pi] using k

variable [Fintype I]
theorem scan_basis (A : Table I) :
    let s := (scan A.row univ.toList).1
    basis A (fun i : s => (i:I)) := by
  intro s
  obtain ⟨_,hi,he⟩ := scan_spec A.row univ.toList
  rw [toList_toFinset,coe_univ,Set.image_univ] at he
  have hh : Set.range (selected A (fun i : s => (i:I))).row = A.row '' ↑s :=
    (Set.image_eq_range A.row (↑s : Set I)).symm
  refine ⟨Subtype.val_injective,?_,?_⟩
  · rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,hh,he]
  · rw [rank_eq_finrank_span_row,← he,Set.image_eq_range]
    exact finrank_span_eq_card hi

end OSG.Many
