import OSGFull.AugRank
import OSGFull.ManyValue
open Matrix ObsGeom Module Finset OSG.Many
noncomputable section
namespace OSG.Aug
variable {R I : Type} [Fintype R] [DecidableEq R]

def checks (A : Table I) (b : I → ℝ) (j : R → I) :=
  ∀ i, i ∉ Set.range j → vanishes A b j i

theorem equivalent (A : Table I) (b : I → ℝ) (j : R → I) (h : basis A j) :
    checks A b j ↔ ∃ x, A *ᵥ x = b := by
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := surjective (selected A j) (h.2.1.trans h.2.2) (b ∘ j)
    change selected A j *ᵥ x = b ∘ j at hx
    refine ⟨x,funext fun i => ?_⟩
    by_cases hi : i ∈ Set.range j
    · obtain ⟨r,rfl⟩ := hi
      exact congrFun hx r
    obtain ⟨y,hy⟩ := (single A b j h i).mp (hc i hi)
    have hy' : selected A j *ᵥ y = b ∘ j := funext fun k => congrFun hy (some k)
    have hd : x-y ∈ LinearMap.ker (selected A j).mulVecLin := by
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,hx,hy',sub_self]
    rw [← kernel A j h,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,sub_eq_zero] at hd
    rw [hd]
    exact congrFun hy none
  · rintro ⟨x,hx⟩ i _
    exact (single A b j h i).mpr ⟨x,funext fun k => congrFun hx (addRow j i k)⟩

theorem physical_test (a : I → View) (j : R → I) (h : basis (axes a) j) :
    checks (axes a) (offsets a) j ↔ test a :=
  (equivalent _ _ _ h).trans (rank_test _ _).symm

omit [DecidableEq R] in
theorem support (a : I → View) (j : R → I) (h : basis (axes a) j)
    (i : I) (hi : i ∉ Set.range j) :
    Function.Injective (addRow j i) ∧ Fintype.card (Option R) ≤ 4 := by
  constructor
  · rintro (_|x) (_|y) he
    · rfl
    · exact (hi ⟨y,he.symm⟩).elim
    · exact (hi ⟨x,he⟩).elim
    exact congrArg some (h.1 he)
  · rw [Fintype.card_option,← h.2.2]
    have hu := (axes a).rank_le_card_width
    rw [Fintype.card_fin] at hu
    omega

theorem slicing [Nonempty I] [Fintype I] [LinearOrder I] (a : I → View) (j : R → I)
    (hj : basis (axes a) j) :
    let A := selected (axes a) j
    let h := offsets a ∘ j
    let w := weight ∘ a
    let p := point ∘ a
    let x := solve A h (mean w p)
    let pass := checks (axes a) (offsets a) j
    0 < D A ∧ (¬pass → ∀ y, ¬physical a y) ∧
    (pass → physical a x ∧ D A * total a x = numerator A h w p ∧
      ∀ y, physical a y →
        total a y = total a x + W w * norm2 (y-x) ∧ total a x ≤ total a y ∧
        (total a x = total a y ↔ y=x)) := by
  simp only [physical_test a j hj]
  exact conditional a j hj

end OSG.Aug
