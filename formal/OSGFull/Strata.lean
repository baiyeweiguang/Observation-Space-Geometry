import OSGFull.Quotient
import Mathlib.Data.Real.Archimedean
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Minors
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem colsum (A : Matrix m m ℝ) (j : m) (c : n → ℝ) (v : n → m → ℝ) (s : Finset n) :
    (A.updateCol j (∑ i ∈ s, c i • v i)).det =
      ∑ i ∈ s, c i * (A.updateCol j (v i)).det := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact det_eq_zero_of_column_eq_zero j (fun i => by simp)
  | @insert a s hn ih =>
    rw [sum_insert hn,sum_insert hn,det_updateCol_add,det_updateCol_smul,ih]

theorem linear (A : Matrix m n ℝ) (y : n → ℝ) (b : m → ℝ) (s : Finset (Option n))
    (hs : s ∈ marked m n) :
    ∃ q : m → Option n, ∃ j : m, Function.Injective q ∧ univ.image q = s ∧ q j = none ∧
    minor (append A (A *ᵥ y - b)) s =
      ((append A (-b)).submatrix id q).det +
        ∑ i, y i * ((append A (-b)).submatrix id (Function.update q j (some i))).det := by
  have hk := (mem_powersetCard.mp (mem_filter.mp hs).1).2
  let e : m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hk])
  let q := fun i => (e i).val
  let j := e.symm ⟨none,(mem_filter.mp hs).2⟩
  have hi : Function.Injective q := fun _ _ h => e.injective (Subtype.ext h)
  have hj : q j = none := by simp [q,j]
  refine ⟨q,j,hi,?_,hj,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).2
    · intro hx
      exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp [q]⟩
  let B := (append A (-b)).submatrix id q
  let v := fun i k => A k i
  have h0 : B.updateCol j (-b) = B := by
    have h : -b = fun k => B k j := by funext k; simp [B,hj,append]
    exact (congrArg (B.updateCol j) h).trans (updateCol_eq_self _ _)
  have h1 (i : n) : B.updateCol j (v i) =
      (append A (-b)).submatrix id (Function.update q j (some i)) := by
    ext k l
    by_cases h : l = j
    · subst l; simp [v,append]
    · simp [B,h,Function.update_of_ne]
  have hy : A *ᵥ y - b = -b + ∑ i, y i • v i := by
    funext k
    simp [v,Finset.sum_apply,mulVec,dotProduct,mul_comm,sub_eq_neg_add]
  have hm : (append A (A *ᵥ y-b)).submatrix id q = B.updateCol j (A *ᵥ y-b) := by
    ext k l
    by_cases h : l = j
    · subst l; simp [hj,append]
    · have he : q l ≠ none := fun hz => h (hi (hz.trans hj.symm))
      rw [updateCol_ne h]
      simp only [B,submatrix_apply]
      cases hl : q l with
      | none => contradiction
      | some _ => rfl
  rw [minor,dif_pos hk]
  change ((append A (A *ᵥ y-b)).submatrix id q).det = _
  rw [hm,hy,det_updateCol_add,h0,colsum]
  simp only [h1,B]

theorem all_slices {ι : Type} (k : ι → ℕ) (A : ∀ i, Matrix (Fin (k i)) n ℝ)
    (y : n → ℝ) (b : ∀ i, Fin (k i) → ℝ)
    (hg : ∀ i, (A i * (A i)ᵀ).det ≠ 0) :
    sInf {d | ∃ i, ∃ q, A i *ᵥ q = b i ∧ d = (y-q) ⬝ᵥ (y-q)} =
      sInf (Set.range fun i => quotient (A i) (A i *ᵥ y-b i)) := by
  apply csInf_eq_csInf_of_forall_exists_le
  · rintro _ ⟨i,q,hq,rfl⟩
    obtain ⟨_,p,hp,he,hl⟩ := project (A i) y (b i) (hg i)
    exact ⟨_,Set.mem_range_self i,hl q hq⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨_,p,hp,he,hl⟩ := project (A i) y (b i) (hg i)
    exact ⟨_,⟨i,p,hp,rfl⟩,he.le⟩

theorem empty_rows (A : Matrix (Fin 0) n ℝ) (y : n → ℝ) (b : Fin 0 → ℝ) :
    quotient A (A *ᵥ y-b) = 0 := by
  rw [← formula]
  simp [detCost]
end OSG.Minors
