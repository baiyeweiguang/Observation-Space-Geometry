import OSGFull.RefRankRect
open Matrix Module ObsGeom Filter Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem lens_orthogonal (q : V3) : lens q *ᵥ q = 0 := by
  rw [lens,smul_mulVec]
  have hv : numerator q *ᵥ q = 0 := by
    funext i
    fin_cases i <;> simp [numerator,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  rw [hv,smul_zero]

theorem feature_orthogonal (q : V3) (v : DOF → ℝ) :
    q ⬝ᵥ (feature 1 q *ᵥ v) = 0 := by
  rw [feature,Matrix.mul_one,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
    lens_orthogonal,zero_dotProduct]

variable {P : Type} {C : Fin 1 → V3} {X : P → V3}

def select (p : P × Fin 2) : P × Axis := (p.1,p.2.castSucc)

def short (C : Fin 1 → V3) (X : P → V3) :=
  (parallel C X).submatrix select id

theorem one_result (v : Col 1 → ℝ) (a : P) (k : Axis) :
    (parallel C X *ᵥ v) (a,k) =
      (feature 1 (X a - C 0) *ᵥ (fun j => v (0,j))) k := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,parallel,block]

theorem short_inj (h : Full C X) : Injective (short C X).mulVec := by
  intro v w he
  apply h.inj
  funext r
  rcases r with ⟨a,k⟩
  let q := X a - C 0
  let f (y : Col 1 → ℝ) := feature 1 q *ᵥ fun j => y (0,j)
  have hf (i : Fin 2) : f v i.castSucc = f w i.castSucc := by
    have ht : (parallel C X *ᵥ v) (a,i.castSucc) = (parallel C X *ᵥ w) (a,i.castSucc) :=
      congrFun he (a,i)
    rw [one_result,one_result] at ht
    exact ht
  have hv : q ⬝ᵥ f v = 0 := feature_orthogonal _ _
  have hw : q ⬝ᵥ f w = 0 := feature_orthogonal _ _
  have h0 : f v 0 = f w 0 := hf 0
  have h1 : f v 1 = f w 1 := hf 1
  simp only [dotProduct,Fin.sum_univ_three,h0,h1] at hv hw
  rw [one_result,one_result]
  change f v k = f w k
  fin_cases k
  · exact h0
  · exact h1
  · exact mul_left_cancel₀ (h.depth a 0) (add_left_cancel (hv.trans hw.symm))

theorem short_sub {Q : Type} (C : Fin 1 → V3) (X : P → V3) (f : Q → P) :
    short C (X ∘ f) =
    (short C X).submatrix (fun p : Q × Fin 2 => (f p.1,p.2)) id := rfl

theorem short_lower {n : ℕ} {C : Fin 1 → V3} {X : Fin n → V3}
    (h : Surjective (short C X).mulVec) : cap 1 n ≤ (parallel C X).rank := by
  have hr : (short C X).rank ≤ (parallel C X).rank :=
    Matrix.rank_submatrix_le select (Equiv.refl _) (parallel C X)
  rw [(surjective_iff_rank _).mp h,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
  rw [single_value]
  omega

theorem short_value (n : ℕ) (hn : n ≤ 3) : attained 1 n := by
  obtain ⟨C,X,h⟩ := single
  have hs : Surjective (short C X).mulVec := by
    rw [surjective_iff_rank,(injective_iff_rank _).mp (short_inj h)]
    simp [DOF,Axis]
  let f := Fin.castLE hn
  have hi : Injective (fun p : Fin n × Fin 2 => (f p.1,p.2)) := by
    intro a b he
    exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst he)) (congrArg (fun r : Fin 3 × Fin 2 => r.2) he)
  have hg : Surjective (short C (X ∘ f)).mulVec := by
    rw [short_sub]
    exact restrict_surjective (short C X) hs hi
  refine ⟨C,X ∘ f,fun a i => h.depth (f a) i,?_⟩
  apply le_antisymm
  · simpa only [Fintype.card_fin] using upper (fun _ : Fin 1 => (1 : M3))
      (fun a i => X (f a) - C i)
  · exact short_lower hg

theorem feature_rank (t n : ℕ) (ht : 0 < t) : attained t n := by
  by_cases h : t = 1
  · subst t
    by_cases hn : n ≤ 3
    · exact short_value n hn
    · exact extend_points single (by decide) (by omega) (by rw [single_value]; omega)
  exact multi t n (by omega)

end OSG.RefRank
