import OSGFull.ManyCamera
open Matrix ObsGeom Module Finset
noncomputable section
namespace OSG.Many
variable {I R : Type} [Fintype I] [Fintype R]
abbrev Table (I : Type) := Matrix I (Fin 3) ℝ
def selected (A : Table I) (j : R → I) : Table R := A.submatrix j id
def basis (A : Table I) (j : R → I) :=
  Function.Injective j ∧ (selected A j).rank = A.rank ∧ A.rank = Fintype.card R

theorem choose_rows (A : Table I) : ∃ j : Fin A.rank → I, basis A j := by
  classical
  obtain ⟨κ,j,hj,hspan,hli⟩ := exists_linearIndependent' ℝ A.row
  letI := hli.finite
  letI := Fintype.ofFinite κ
  have he : A.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_row,← hspan,finrank_span_eq_card hli]
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by simp [he])
  refine ⟨j ∘ e,hj.comp e.injective,?_,(Fintype.card_fin _).symm⟩
  rw [rank_eq_finrank_span_row]
  have hrow : (selected A (j ∘ e)).row = (A.row ∘ j) ∘ e := rfl
  rw [hrow,e.surjective.range_comp,hspan]
  exact (rank_eq_finrank_span_row A).symm

theorem sizes [Nonempty I] (a : I → View) :
    (axes a).rank = 1 ∨ (axes a).rank = 2 ∨ (axes a).rank = 3 := by
  have h := (axes a).rank_le_card_width
  rw [Fintype.card_fin] at h
  have hn : (axes a).rank ≠ 0 := by
    intro hz
    rw [rank_eq_finrank_span_row,Submodule.finrank_eq_zero] at hz
    obtain ⟨i⟩ := ‹Nonempty I›
    have hh : axis (a i) ∈ Submodule.span ℝ (Set.range (axes a).row) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [hz,Submodule.mem_bot] at hh
    have := norm_axis (a i)
    rw [hh,zero_dotProduct] at this
    exact zero_ne_one this
  omega

omit [Fintype I] in
theorem rank_test (A : Table I) (b : I → ℝ) :
    (Minors.append A b).rank = A.rank ↔ ∃ x, A *ᵥ x = b := by
  have hv (q : Option (Fin 3) → ℝ) :
      Minors.append A b *ᵥ q = q none • b + A *ᵥ (q ∘ some) := by
    funext i
    simp [Minors.append,mulVec,dotProduct,Fintype.sum_option,mul_comm]
  have hsub : LinearMap.range A.mulVecLin ≤ LinearMap.range (Minors.append A b).mulVecLin := by
    rintro y ⟨x,rfl⟩
    refine ⟨fun i => i.elim 0 x,?_⟩
    rw [mulVecLin_apply,hv]
    change (0:ℝ) • b + A *ᵥ x = _
    rw [zero_smul,zero_add,mulVecLin_apply]
  constructor
  · intro h
    have hh := Submodule.eq_of_le_of_finrank_eq hsub h.symm
    change b ∈ LinearMap.range A.mulVecLin
    rw [hh]
    refine ⟨fun i => i.elim 1 0,?_⟩
    rw [mulVecLin_apply,hv]
    change (1:ℝ) • b + A *ᵥ (0:V3) = _
    simp
  · rintro ⟨x,hx⟩
    have e : LinearMap.range (Minors.append A b).mulVecLin = LinearMap.range A.mulVecLin := by
      apply le_antisymm _ hsub
      rintro _ ⟨q,rfl⟩
      refine ⟨q none • x + q ∘ some,?_⟩
      rw [mulVecLin_apply,mulVecLin_apply,hv,mulVec_add,mulVec_smul,hx]
    rw [rank,rank,e]

omit [Fintype I] in
theorem kernel (A : Table I) (j : R → I) (h : basis A j) :
    LinearMap.ker A.mulVecLin = LinearMap.ker (selected A j).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    exact funext fun i => congrFun (show A *ᵥ x = 0 from hx) (j i)
  · have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := (selected A j).mulVecLin.finrank_range_add_finrank_ker
    change A.rank + _ = _ at h₁
    change (selected A j).rank + _ = _ at h₂
    rw [h.2.1] at h₂
    omega

omit [Fintype I] in
theorem recover (A : Table I) (b : I → ℝ) (j : R → I) (h : basis A j)
    (ht : (Minors.append A b).rank = A.rank) (x : V3) :
    A *ᵥ x = b ↔ selected A j *ᵥ x = b ∘ j := by
  constructor
  · intro he
    exact funext fun i => congrFun he (j i)
  · intro hx
    obtain ⟨y,hy⟩ := (rank_test A b).mp ht
    have hh : selected A j *ᵥ y = b ∘ j := funext fun i => congrFun hy (j i)
    have hz : x-y ∈ LinearMap.ker (selected A j).mulVecLin := by
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,hx,hh,sub_self]
    rw [← kernel A j h,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,hy,sub_eq_zero] at hz
    exact hz

theorem gram_pos [DecidableEq R] (A : Table R) (h : A.rank = Fintype.card R) :
    0 < (A*Aᵀ).det := by
  have hi : Function.Injective Aᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
    have hm := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
    change Aᵀ.rank + _ = _ at hm
    rw [rank_transpose,h,finrank_pi] at hm
    omega
  have hp : (A*Aᵀ).PosDef := by
    simpa using (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).conjTranspose_mul_mul_same
      (show Function.Injective Aᵀ.mulVec from hi)
  exact hp.det_pos
end OSG.Many
