import OSGFull.Binet
open Matrix Finset ObsGeom
noncomputable section
namespace OSG.Minors
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def append (A : Matrix m n ℝ) (e : m → ℝ) : Matrix m (Option n) ℝ :=
  Matrix.of fun i j => Option.elim j (e i) (A i)

def marked (m n : Type) [Fintype m] [Fintype n] [DecidableEq n] :=
  ((univ : Finset (Option n)).powersetCard (Fintype.card m)).filter (none ∈ ·)

def numerator (A : Matrix m n ℝ) (e : m → ℝ) :=
  ∑ s ∈ marked m n, minor (append A e) s ^ 2
def denominator (A : Matrix m n ℝ) :=
  ∑ s ∈ (univ : Finset n).powersetCard (Fintype.card m), minor A s ^ 2

omit [Fintype n] [DecidableEq n] in
theorem missing (A : Matrix m n ℝ) (e : m → ℝ) (s : Finset (Option n)) (hs : none ∉ s) :
    minor (append A e) s = minor (append A 0) s := by
  unfold minor
  split
  · rename_i h
    let q : m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
    apply congrArg Matrix.det
    ext i j
    change append A e i (q j).val = append A 0 i (q j).val
    cases he : (q j).val with
    | some k => rfl
    | none => exact False.elim (hs (he ▸ (q j).property))
  · rfl

omit [Fintype n] [DecidableEq n] in
theorem zero_mark (A : Matrix m n ℝ) (s : Finset (Option n)) (hs : none ∈ s) :
    minor (append A 0) s = 0 := by
  unfold minor
  split
  · rename_i h
    let q : m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
    apply det_eq_zero_of_column_eq_zero (q.symm ⟨none,hs⟩)
    intro i
    change append A 0 i (q (q.symm ⟨none,hs⟩)).val = 0
    rw [Equiv.apply_symm_apply]
    rfl
  · rfl

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem appended (A : Matrix m n ℝ) (e : m → ℝ) :
    append A e * (append A e)ᵀ = plusDyad (A*Aᵀ) e := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_option,plusDyad,append,add_comm]

theorem add_one (A : Matrix m n ℝ) (e : m → ℝ) :
    (plusDyad (A*Aᵀ) e).det = numerator A e + denominator A := by
  let S := (univ : Finset (Option n)).powersetCard (Fintype.card m)
  let G := fun z s => minor (append A z) s ^ 2
  have split (z) : (plusDyad (A*Aᵀ) z).det = numerator A z +
      ∑ s ∈ S with none ∉ s, G z s := by
    rw [← appended,binet]
    exact (sum_filter_add_sum_filter_not S (none ∈ ·) (G z)).symm
  have hz : numerator A 0 = 0 := by
    apply sum_eq_zero
    intro s hs
    rw [zero_mark _ _ (mem_filter.mp hs).2];norm_num
  have he : plusDyad (A*Aᵀ) 0 = A*Aᵀ := by
    ext i j
    simp [plusDyad,Matrix.mul_apply]
  have hc := split 0
  rw [hz,zero_add,he,binet] at hc
  rw [split]
  apply congrArg (numerator A e + ·)
  refine Eq.trans ?_ hc.symm
  apply sum_congr rfl
  intro s hs
  unfold G
  rw [missing _ _ _ (mem_filter.mp hs).2]

def quotient (A : Matrix m n ℝ) (e : m → ℝ) := numerator A e / denominator A

theorem formula (A : Matrix m n ℝ) (e : m → ℝ) :
    detCost A e = quotient A e := by
  have h : (A*Aᵀ).det = denominator A := binet _
  rw [detCost,add_one,h,add_sub_cancel_right,quotient]

theorem project (A : Matrix m n ℝ) (y : n → ℝ) (b : m → ℝ)
    (hg : (A*Aᵀ).det ≠ 0) :
    let e := A *ᵥ y - b
    e ⬝ᵥ ((A*Aᵀ)⁻¹ *ᵥ e) = quotient A e ∧
      ∃ p, A *ᵥ p = b ∧ (y-p) ⬝ᵥ (y-p) = quotient A e ∧
        ∀ q, A *ᵥ q = b → quotient A e ≤ (y-q) ⬝ᵥ (y-q) := by
  intro e
  rw [← formula]
  have he : (A*Aᵀ) *ᵥ ((A*Aᵀ)⁻¹ *ᵥ e) = e := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),one_mulVec]
  obtain ⟨p,hp,ho,_⟩ := det_affine_min A y b hg
  refine ⟨?_,p,hp,ho,fun q hq => det_lower A y q b hg hq⟩
  rw [detCost,det_residual _ _ e he,eq_div_iff hg]
  ring
end OSG.Minors
