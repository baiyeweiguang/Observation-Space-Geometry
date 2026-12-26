import OSGFull.SlotFlat
open Set Filter Matrix OSG.Flow OSG.Train OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot

theorem reindex_pos {n m : Type} [Fintype n] [Fintype m] (H : Matrix n n ℝ)
    (hp : H.PosDef) (e : m ≃ n) : (H.submatrix e e).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(hp.posSemidef.submatrix e).isHermitian,?_⟩
  intro v hv
  let w := v ∘ e.symm
  have hw : w ≠ 0 := by
    intro h
    exact hv (funext fun i => by simpa [w] using congrFun h (e i))
  have he := hp.dotProduct_mulVec_pos hw
  rw [star_trivial] at he ⊢
  have h (i : m) : (H.submatrix e e *ᵥ v) i = (H *ᵥ w) (e i) := by
    simpa [w,mulVec,dotProduct] using e.sum_comp (fun j => H (e i) j * w j)
  unfold dotProduct
  have hs := e.sum_comp (fun j => w j * (H *ᵥ w) j)
  simp only [w,Function.comp_apply,Equiv.symm_apply_apply] at hs
  simp only [h]
  exact lt_of_lt_of_eq he hs.symm

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Left (D : RefRank.Cut I) := ↥D.1 × RefRank.DOF
abbrev Right (D : RefRank.Cut I) := ↥(D.1ᶜ) × RefRank.DOF

def splitIndex (D : RefRank.Cut I) : Left D ⊕ Right D ≃ I × RefRank.DOF where
  toFun := Sum.elim (fun t => (t.1.val,t.2)) (fun t => (t.1.val,t.2))
  invFun := fun t => if h : t.1 ∈ D.1 then .inl (⟨t.1,h⟩,t.2)
    else .inr (⟨t.1,Finset.mem_compl.mpr h⟩,t.2)
  left_inv := by
    rintro (⟨⟨i,hi⟩,k⟩|⟨⟨i,hi⟩,k⟩)
    · simp [hi]
    · simp [Finset.mem_compl.mp hi]
  right_inv := by
    rintro ⟨i,k⟩
    dsimp
    split <;> rfl

theorem penalty_mixed (A : I → ℝ) (x : Pose I) {i j : I} (h : i ≠ j)
    (k l : RefRank.DOF) :
    second (penalty A 0) x (nest (basisVector j k)) (nest (basisVector i l)) = 0 := by
  rw [penalty_second]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  change 2*A a*basisVector j k (a,b) * basisVector i l (a,b) = 0
  by_cases e : a=i
  · subst a;simp [basisVector,Pi.single_apply,h]
  · simp [basisVector,Pi.single_apply,e]

end OSG.Slot
