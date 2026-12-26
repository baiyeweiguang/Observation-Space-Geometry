import ObsGeom.DetProfile
import Mathlib.Data.Finset.Powerset
open Matrix Finset Function
noncomputable section
namespace OSG.Minors
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def term (A : Matrix m n ℝ) (p : m → n) :=
  (A.submatrix id p).det * ∏ i, A i (p i)

omit [DecidableEq n] in
theorem gram (A : Matrix m n ℝ) :
    (A*Aᵀ).det = ∑ p : m → n, term A p := by
  simp only [term,det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,
    Fintype.piFinset_univ,transpose_apply,Finset.sum_mul,submatrix_apply,id_eq,
    prod_mul_distrib,mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype n] [DecidableEq n] in
theorem repeat_zero (A : Matrix m n ℝ) (p : m → n) (h : ¬Injective p) : term A p = 0 := by
  unfold Injective at h
  push_neg at h
  obtain ⟨i,j,he,hne⟩ := h
  unfold term
  rw [det_zero_of_column_eq hne (by intro k; simp [he]),zero_mul]

def minor (A : Matrix m n ℝ) (s : Finset n) :=
  if h : s.card = Fintype.card m then
    let e : m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
    (A.submatrix id (fun i => (e i).val)).det
  else 0

omit [Fintype n] in
theorem square (A : Matrix m n ℝ) (s : Finset n) (hs : s.card = Fintype.card m)
    [Fintype n] :
    minor A s ^ 2 = ∑ p : m → n, if univ.image p ⊆ s then term A p else 0 := by
  let e : m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hs])
  let v := fun i => (e i).val
  let B := A.submatrix id v
  have hm : minor A s = B.det := by rw [minor,dif_pos hs]
  rw [hm,sq,show B.det * B.det = (B * Bᵀ).det by rw [det_mul,det_transpose],gram,← sum_filter]
  refine sum_bij (fun p _ => v ∘ p) ?_ ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,image_subset_iff.mpr fun i _ => (e (p i)).property⟩
  · intro p _ q _ he
    exact funext fun i => e.injective (Subtype.ext (congrFun he i))
  · intro p hp
    have hsub := (mem_filter.mp hp).2
    let q := fun i => e.symm ⟨p i,hsub (mem_image_of_mem p (mem_univ i))⟩
    exact ⟨q,mem_univ _,by funext i;simp [v,q]⟩
  · intro p _
    rfl

theorem binet (A : Matrix m n ℝ) :
    (A*Aᵀ).det = ∑ s ∈ (univ : Finset n).powersetCard (Fintype.card m), minor A s ^ 2 := by
  let S := (univ : Finset n).powersetCard (Fintype.card m)
  have hs : ∀ s ∈ S, s.card = Fintype.card m := fun _ h => (mem_powersetCard.mp h).2
  rw [gram, sum_congr (s₁ := S) rfl (fun s h => square A s (hs _ h)),Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Injective p
  · have hc : (univ.image p).card = Fintype.card m :=
      (card_image_of_injective _ hp).trans card_univ
    have hmem : univ.image p ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    rw [sum_eq_single_of_mem _ hmem,if_pos (Subset.rfl)]
    intro s hne hn
    exact if_neg fun hu => hn (eq_of_subset_of_card_le hu (le_of_eq ((hs _ hne).trans hc.symm))).symm
  · simp [repeat_zero A p hp]
end OSG.Minors
