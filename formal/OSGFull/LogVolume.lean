import OSGFull.Order
open Matrix
noncomputable section
namespace OSG.Order
variable {n : Type} [Fintype n] [DecidableEq n]
def volume (A : Sq n) := -Real.log (1-A).det
def leading (a : n → ℝ) (r : ℕ) (i : n) := if (pos n i).val < r then a i else 0
def price (a : n → ℝ) (r : ℕ) := ∑ i, -Real.log (1-leading a r i)

theorem log_sum (A U : Sq n) (x : n → ℝ)
    (hu : Uᵀ*U=1) (hd : Uᵀ*A*U = diagonal x) (hx : ∀ i, x i < 1) :
    volume A = ∑ i, -Real.log (1-x i) := by
  have he : Uᵀ*(1-A)*U = diagonal (fun i => 1-x i) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu,hd]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hu,det_one,one_mul,
    det_diagonal] at hh
  rw [volume,hh,Real.log_prod (fun i _ => (sub_pos.mpr (hx i)).ne'),Finset.sum_neg_distrib]

theorem below {A : Sq n} (h : A.IsHermitian) (hp : (1-A).PosDef) :
    ∀ i, h.eigenvalues i < 1 := by
  let U := rot h
  have hin : Function.Injective U.mulVec := by
    intro x y e
    have he := congrArg (fun v => Uᵀ *ᵥ v) e
    simpa only [mulVec_mulVec,U,(axes h).2.1,one_mulVec] using he
  have hg : (Uᵀ*(1-A)*U).PosDef := by simpa using hp.conjTranspose_mul_mul_same hin
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,show Uᵀ*U=1 from (axes h).2.1,
    show Uᵀ*A*U = _ from (axes h).2.2] at hg
  intro i
  simpa using hg.diag_pos (i := i)

theorem rank_tail {A : Sq n} (h : A.PosSemidef) {i : n} (hi : A.rank ≤ (pos n i).val) :
    h.isHermitian.eigenvalues i = 0 := by
  classical
  by_contra hz
  let S := {j // h.isHermitian.eigenvalues j ≠ 0}
  have he : ∀ j, pos n j ≤ pos n i → h.isHermitian.eigenvalues j ≠ 0 :=
    fun _ hj => (lt_of_lt_of_le (lt_of_le_of_ne (h.eigenvalues_nonneg i) (Ne.symm hz))
      (h.isHermitian.eigenvalues₀_antitone hj)).ne'
  let f : Fin ((pos n i).val+1) → S := fun j =>
    ⟨(pos n).symm ⟨j.val,j.isLt.trans_le (pos n i).isLt⟩,he _ (by
      rw [Equiv.apply_symm_apply]
      exact Nat.le_of_lt_succ j.isLt)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hu := congrArg (fun z : S => (pos n z.val).val) hxy
    simp only [f,Equiv.apply_symm_apply] at hu
    exact Fin.ext hu
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hc
  rw [h.isHermitian.rank_eq_card_non_zero_eigs] at hi
  exact (Nat.not_succ_le_self _) (hc.trans hi)

theorem extremum {A B : Sq n} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hp : (1-B).PosDef) (r : ℕ) (hr : A.rank ≤ r)
    (hle : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) :
    volume A ≤ price hb.isHermitian.eigenvalues (min r B.rank) := by
  have hl := ordered ha.isHermitian hb.isHermitian hle
  have hh := below hb.isHermitian hp
  rw [log_sum A _ _ (axes ha.isHermitian).2.1 (axes ha.isHermitian).2.2
    (fun i => (hl i).trans_lt (hh i)),price]
  refine Finset.sum_le_sum fun i _ => neg_le_neg ?_
  have hc : ha.isHermitian.eigenvalues i ≤
      leading hb.isHermitian.eigenvalues (min r B.rank) i := by
    unfold leading
    split
    · exact hl i
    · rename_i h
      rcases le_or_gt r (pos n i).val with h₁|h₁
      · exact (rank_tail ha (hr.trans h₁)).le
      · have h₂ : B.rank ≤ (pos n i).val := by omega
        exact (hl i).trans (rank_tail hb h₂).le
  apply Real.log_le_log _ (sub_le_sub_left hc _)
  unfold leading
  split
  · exact sub_pos.mpr (hh i)
  · norm_num
end OSG.Order
