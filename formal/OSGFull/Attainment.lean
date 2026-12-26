import OSGFull.Transport
noncomputable section
open Matrix
namespace OSG.Flow

theorem sharp_example :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M := diagonal (![1/2,3/2] : Fin 2 → ℝ)
    let h := (![Real.sqrt 3,1] : Fin 2 → ℝ)
    ∃ hp : M.PosDef, S.PosDef ∧ h ≠ 0 ∧ S *ᵥ h = h ∧
    ∃ i j, let x := hp.isHermitian.eigenvalues
           let g := Query.score S h (improve S M h 0) - Query.score S h 0
           (∀ a, x i ≤ x a ∧ x a ≤ x j) ∧ x j / x i = 3 ∧
           g / gap S h 0 = 4*(x j/x i)/(1+x j/x i)^2 ∧
           4*(x j/x i)/(1+x j/x i)^2 = Real.exp (-Certificate.defect (M*S)) := by
  let M := diagonal (![1/2,3/2] : Fin 2 → ℝ)
  let h := (![Real.sqrt 3,1] : Fin 2 → ℝ)
  obtain ⟨hp,hz,hl,hu⟩ := Certificate.equality_case
  let x := hp.isHermitian.eigenvalues
  have hs : Set.range x = Set.range (![1/2,3/2] : Fin 2 → ℝ) := by
    rw [show Set.range x = _ from hp.isHermitian.spectrum_real_eq_range_eigenvalues.symm]
    simp
  obtain ⟨i,hi⟩ : ∃ i, x i = 1/2 := by
    change (1/2:ℝ) ∈ Set.range x
    rw [hs]
    exact ⟨0,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, x j = 3/2 := by
    change (3/2:ℝ) ∈ Set.range x
    rw [hs]
    exact ⟨1,rfl⟩
  refine ⟨hp,Matrix.PosDef.one,hz,one_mulVec _,i,j,?_⟩
  change (∀ a, x i ≤ x a ∧ x a ≤ x j) ∧ x j / x i = 3 ∧ _
  have hb : ∀ a, x i ≤ x a ∧ x a ≤ x j := by
    intro a
    have ha : x a ∈ Set.range (![1/2,3/2] : Fin 2 → ℝ) := hs ▸ Set.mem_range_self a
    obtain ⟨s,hsa⟩ := ha
    rw [hi,hj,← hsa]
    fin_cases s <;> norm_num
  have hk : x j / x i = 3 := by rw [hi,hj];norm_num
  refine ⟨hb,hk,?_,?_⟩
  · have hq := (sharp_fraction (1 : Matrix (Fin 2) (Fin 2) ℝ) M 1 h h 0
      Matrix.PosDef.one hp isUnit_one (by simp) (one_mulVec _) (by rw [mulVec_zero,sub_zero];exact hz)).2.2.1
    rw [hk]
    simpa only [one_mulVec,inv_one,mulVec_zero,sub_zero,mul_comm] using hq.trans
      (by simpa only [M,h,one_mulVec,inv_one,mulVec_zero,sub_zero,mul_comm] using hu.symm)
  · rw [hk,Matrix.mul_one]
    exact hl.symm
end OSG.Flow
