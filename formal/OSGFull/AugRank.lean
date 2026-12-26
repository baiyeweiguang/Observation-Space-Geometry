import OSGFull.ManyRank
open Matrix ObsGeom Module Finset OSG.Many
noncomputable section
namespace OSG.Aug
variable {R I N : Type} [Fintype R] [DecidableEq R] [Fintype N]

omit [DecidableEq R] in
theorem columns (A : Matrix R N ℝ) (f : R → N) :
    (A.submatrix id f).rank ≤ A.rank := by
  rw [← rank_transpose,← rank_transpose A]
  exact rank_submatrix_le f (Equiv.refl R) Aᵀ

omit [DecidableEq R] in
theorem surjective (A : Matrix R N ℝ) (h : A.rank = Fintype.card R) :
    Function.Surjective A.mulVecLin := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi]
  exact h

theorem drop_iff [DecidableEq N] (A : Matrix R N ℝ) :
    A.rank < Fintype.card R ↔
      ∀ f : R → N, Function.Injective f → (A.submatrix id f).det = 0 := by
  constructor
  · intro h f _
    by_contra hn
    have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    exact h.not_ge ((rank_of_isUnit _ hu).symm.trans_le (columns A f))
  intro h
  by_contra! hf
  have hd : (A * Aᵀ).det = 0 := by
    rw [Minors.binet]
    apply sum_eq_zero
    intro s hs
    have hk := (mem_powersetCard.mp hs).2
    let e : R ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hk])
    have hi : Function.Injective (fun i => (e i).val) :=
      fun _ _ h' => e.injective (Subtype.ext h')
    rw [Minors.minor,dif_pos hk]
    exact (congrArg (fun x : ℝ => x^2) (h _ hi)).trans (by norm_num)
  have hu := mulVec_surjective_iff_isUnit.mp (surjective (A*Aᵀ)
    ((rank_self_mul_transpose A).trans (le_antisymm A.rank_le_card_height hf)))
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)) hd

omit [Fintype R] [DecidableEq R] in
theorem append_lower (A : Table R) (b : R → ℝ) : A.rank ≤ (Minors.append A b).rank := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => i.elim 0 x,?_⟩
  funext i
  simp [mulVec,dotProduct,Fintype.sum_option,Minors.append]

def addRow (j : R → I) (i : I) (k : Option R) := k.elim i j

omit [DecidableEq R] in
theorem rank_extra (A : Table I) (j : R → I) (h : basis A j) (i : I) :
    (selected A (addRow j i)).rank = Fintype.card R := by
  apply le_antisymm
  · exact (rank_submatrix_le (addRow j i) (Equiv.refl _) A).trans_eq h.2.2
  exact (h.2.1.trans h.2.2).symm.trans_le
    (rank_submatrix_le some (Equiv.refl _) (selected A (addRow j i)))

def vanishes (A : Table I) (b : I → ℝ) (j : R → I) (i : I) :=
  ∀ f : Option R → Option (Fin 3), Function.Injective f →
    ((Minors.append A b).submatrix (addRow j i) f).det = 0

theorem single (A : Table I) (b : I → ℝ) (j : R → I) (h : basis A j) (i : I) :
    vanishes A b j i ↔
      ∃ x, selected A (addRow j i) *ᵥ x = b ∘ addRow j i := by
  let L := selected A (addRow j i)
  let B := b ∘ addRow j i
  change (∀ f, Function.Injective f → ((Minors.append L B).submatrix id f).det = 0) ↔ _
  rw [← drop_iff,← rank_test, Fintype.card_option]
  have hl : L.rank = Fintype.card R := rank_extra A j h i
  have he := append_lower L B
  change _ ↔ (Minors.append L B).rank = L.rank
  omega

end OSG.Aug
