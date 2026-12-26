import OSGFull.RefRankCost
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem lens_of_parallel {q v : V3} (h : q ⨯₃ v = 0) : lens q *ᵥ v = 0 := by
  rw [lens,smul_mulVec]
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  simp [cross_apply] at h1 h2
  have he : numerator q *ᵥ v = 0 := by
    funext i
    fin_cases i <;> simp [numerator,mulVec,dotProduct,Fin.sum_univ_three] <;> linarith
  rw [he,smul_zero]

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq P]

theorem stack_inj {U : K → M3} {q : P → K → V3} (he : (hessian U q).PosDef) :
    Function.Injective (stack U q).mulVec :=
  (gram_ne_iff _).mp (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp he.isUnit))

theorem no_blind {U : K → M3} {q : P → K → V3} (he : (hessian U q).PosDef)
    {a : P} {w : V3} (h : ∀ i, (lens (q a i) * U i) *ᵥ w = 0) : w = 0 := by
  let v : Points P := fun p => if p.1 = a then w p.2 else 0
  have hv : stack U q *ᵥ v = 0 := by
    funext r
    rcases r with ⟨b,i,k⟩
    rw [stack_apply]
    by_cases hb : b = a
    · subst b
      simpa [v] using congrFun (h i) k
    · have hz : (fun j => v (b,j)) = 0 := by funext j; simp [v,hb]
      rw [hz,mulVec_zero]
      rfl
  have hz := stack_inj he (hv.trans (mulVec_zero _).symm)
  funext j
  simpa [v] using congrFun hz (a,j)

variable [DecidableEq K]

theorem triangulated {s : Scene K P} (hs : visible s) (he : Exact (orientation s) (sight s))
    (a : P) : ∃ i j, (s.2.2 a - s.2.1 i) ⨯₃ (s.2.2 a - s.2.1 j) ≠ 0 := by
  by_contra! hn
  cases isEmpty_or_nonempty K with
  | inl hk =>
    have h := no_blind he.2.1 (a := a) (w := ![1,0,0]) (fun i => isEmptyElim i)
    exact one_ne_zero (congrFun h 0)
  | inr hk =>
    obtain ⟨j⟩ := hk
    have h : s.2.2 a - s.2.1 j = 0 := by
      apply no_blind he.2.1 (a := a)
      intro i
      rw [← mulVec_mulVec]
      apply lens_of_parallel
      rw [sight,ro_cross_transport (calibrated s i),hn,mulVec_zero]
    have hp := hs a j
    rw [sight,h,mulVec_zero,Pi.zero_apply] at hp
    exact lt_irrefl _ hp

end OSG.RefRank
