import OSGFull.RefRankRational
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {I J K : Type}

def MatRat (x : X) (A : X → Matrix I J ℝ) :=
  ∀ i j, RatAt x (fun y => A y i j)

theorem MatRat.tr {A : X → Matrix I J ℝ} (h : MatRat x A) :
    MatRat x (fun y => (A y)ᵀ) := fun i j => h j i

theorem MatRat.neg {A : X → Matrix I J ℝ} (h : MatRat x A) :
    MatRat x (fun y => -A y) := fun i j => (h i j).neg

theorem MatRat.add {A B : X → Matrix I J ℝ} (h : MatRat x A) (g : MatRat x B) :
    MatRat x (fun y => A y + B y) := fun i j => (h i j).add (g i j)

theorem MatRat.mul [Fintype J] {A : X → Matrix I J ℝ} {B : X → Matrix J K ℝ}
    (h : MatRat x A) (g : MatRat x B) : MatRat x (fun y => A y * B y) :=
  fun i j => RatAt.sum Finset.univ (fun k y => A y i k * B y k j) fun k => (h i k).mul (g k j)

theorem MatRat.det [Fintype I] [DecidableEq I] {A : X → Matrix I I ℝ}
    (h : MatRat x A) : RatAt x (fun y => (A y).det) := by
  simp only [Matrix.det_apply']
  exact RatAt.sum Finset.univ (fun σ y => (Equiv.Perm.sign σ : ℤ) * ∏ i, A y (σ i) i)
    fun σ => (RatAt.const _ _).mul
      (RatAt.product Finset.univ (fun i y => A y (σ i) i) fun i => h _ _)

theorem MatRat.adj [Fintype I] [DecidableEq I] {A : X → Matrix I I ℝ}
    (h : MatRat x A) : MatRat x (fun y => (A y).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_apply]
  apply MatRat.det (A := fun y => (A y).updateRow j (Pi.single i 1))
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact RatAt.const _ _
  · simp only [Matrix.updateRow_ne he]
    exact h a b

theorem MatRat.inv [Fintype I] [DecidableEq I] {A : X → Matrix I I ℝ}
    (h : MatRat x A) (hn : IsUnit (A x)) : MatRat x (fun y => (A y)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (h.det.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hn))).mul
    (h.adj i j)

variable [Fintype I] [Fintype J]

theorem pick_rows (A : Matrix I J ℝ) : ∃ j : Fin A.rank → I,
    (A.submatrix j id).rank = A.rank := by
  classical
  obtain ⟨κ,j,_,hspan,hli⟩ := exists_linearIndependent' ℝ A.row
  letI := hli.finite
  letI := Fintype.ofFinite κ
  have he : A.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_row,← hspan,finrank_span_eq_card hli]
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by simp [he])
  refine ⟨j ∘ e,?_⟩
  rw [rank_eq_finrank_span_row]
  have hrow : (A.submatrix (j ∘ e) id).row = (A.row ∘ j) ∘ e := rfl
  rw [hrow,e.surjective.range_comp,hspan]
  exact (rank_eq_finrank_span_row A).symm

theorem MatRat.maximal {A : X → Matrix I J ℝ} (h : MatRat x A) :
    Generic (fun y => (A x).rank ≤ (A y).rank) := by
  obtain ⟨j,hj⟩ := pick_rows (A x)
  let B := fun y => (A y).submatrix j id
  have hr : MatRat x B := fun i k => h (j i) k
  have hn : Function.Injective ((B x)ᵀ).mulVec := by
    rw [injective_iff_rank,rank_transpose,Fintype.card_fin]
    exact hj
  have hg := (hr.tr.tr.mul hr.tr).det.ne ((gram_ne_iff _).mpr hn)
  apply hg.mono
  intro y hy
  have he := (injective_iff_rank _).mp ((gram_ne_iff (B y)ᵀ).mp hy)
  rw [rank_transpose,Fintype.card_fin] at he
  exact he.symm.trans_le (Matrix.rank_submatrix_le j (Equiv.refl J) (A y))

end OSG.RefRank
