import OSGFull.ScalarEquation
open Matrix Module
noncomputable section
namespace OSG.LocalFamily
variable {G V : Type} [Fintype G] [AddCommGroup V] [Module ℝ V]
abbrev Label (w : G → ℕ) := Σ g, Fin (w g)

def minor {w : G → ℕ} (N : V →ₗ[ℝ] (Label w → ℝ)) (columns : Label w → V) (g : G) :=
  Matrix.of fun i j : Fin (w g) => N (columns ⟨g,j⟩) ⟨g,i⟩

/-- Forward substitution for any finite number of levels with unrelated
    sizes and any number of independent groups at the same level. -/
theorem triangular {w : G → ℕ} (level : G → ℕ) (N : V →ₗ[ℝ] (Label w → ℝ))
    (columns : Label w → V) (hp : ∀ g, (minor N columns g).det ≠ 0)
    (hz : ∀ g k, level g ≤ level k → g ≠ k →
      ∀ i j, N (columns ⟨k,j⟩) ⟨g,i⟩ = 0) :
    Function.Surjective N := by
  classical
  intro b
  have step (d : ℕ) : ∃ x, ∀ g, level g < d → ∀ i, N x ⟨g,i⟩ = b ⟨g,i⟩ := by
    induction d with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ d ih =>
      obtain ⟨x,hx⟩ := ih
      have localSolve (g : G) : ∃ u : Fin (w g) → ℝ,
          minor N columns g *ᵥ u = fun i => b ⟨g,i⟩ - N x ⟨g,i⟩ :=
        Matrix.mulVec_surjective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hp g))) _
      choose u hu using localSolve
      let t (k : G) := ∑ j, (u k j) • columns ⟨k,j⟩
      let A := Finset.univ.filter fun k => level k = d
      refine ⟨x + ∑ k ∈ A, t k, fun g h i => ?_⟩
      have hz' (k : G) (hk : k ∈ A) (hn : k ≠ g) : N (t k) ⟨g,i⟩ = 0 := by
        have hd := (Finset.mem_filter.mp hk).2
        have ha := hz g k (by omega) (Ne.symm hn) i
        simp [t,map_sum,Finset.sum_apply,ha]
      rw [map_add,map_sum,Pi.add_apply,Finset.sum_apply]
      by_cases he : level g = d
      · rw [Finset.sum_eq_single_of_mem g (by simp [A,he]) hz']
        have ht : N (t g) ⟨g,i⟩ = b ⟨g,i⟩ - N x ⟨g,i⟩ := by
          rw [← show (minor N columns g *ᵥ u g) i = b ⟨g,i⟩ - N x ⟨g,i⟩ from congrFun (hu g) i]
          simp [t,map_sum,Finset.sum_apply,mulVec,dotProduct,minor,mul_comm]
        rw [ht,add_sub_cancel]
      · rw [Finset.sum_eq_zero (fun k hk => hz' k hk (fun e => by
          subst k;exact he (Finset.mem_filter.mp hk).2)),add_zero]
        exact hx g (by omega) i
  obtain ⟨x,hx⟩ := step (Finset.univ.sup level + 1)
  refine ⟨x,?_⟩
  funext ⟨g,i⟩
  exact hx g (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ g))) i
end OSG.LocalFamily
