import Mathlib.Tactic.FinCases
import OSGPath.Allocation
noncomputable section
open Matrix Finset
namespace OSG.Certificate
variable {n : Type} [Fintype n] [DecidableEq n]
theorem conditioned [Nonempty n] (F : Matrix n n ℝ) (h : F.PosDef)
    (r : n → ℝ) (hr : r ≠ 0) :
    let x := h.isHermitian.eigenvalues
    ∃ i j, (∀ l, x i ≤ x l) ∧ (∀ l, x l ≤ x j) ∧
      Real.exp (-defect F) ≤ 4*x i*x j/(x i+x j)^2 ∧
      4*x i*x j/(x i+x j)^2 ≤ (r ⬝ᵥ F *ᵥ r)^2 / ((r ⬝ᵥ r) * ((F *ᵥ r) ⬝ᵥ F *ᵥ r)) := by
  let U : Matrix n n ℝ := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  have ho : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have hd : Uᵀ * F * U = diagonal x := by
    simpa only [U,x,Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hu (a b : n → ℝ) : (Uᵀ *ᵥ a) ⬝ᵥ Uᵀ *ᵥ b = a ⬝ᵥ b := by
    rw [mulVec_transpose U a,← dotProduct_mulVec,mulVec_mulVec,ho,one_mulVec]
  let v := Uᵀ *ᵥ r
  have he : Uᵀ *ᵥ (F *ᵥ r) = (diagonal x) *ᵥ v := by
    unfold v
    rw [← hd, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ U, ho, Matrix.mul_one]
  have self (v : n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    · exact Ne.symm (mt dotProduct_self_eq_zero.mp hv)
  have ha := self r hr
  have hf : F *ᵥ r ≠ 0 := by
    intro ef
    have hv := h.dotProduct_mulVec_pos hr
    rw [ef, dotProduct_zero] at hv
    exact (lt_irrefl _ hv)
  have hb := self _ hf
  let w := fun i => (v i)^2/(r ⬝ᵥ r)
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (sq_nonneg _) ha.le
  have hs : ∑ i, w i = 1 := by
    unfold w v
    simp only [sq, ← Finset.sum_div]
    change ((Uᵀ *ᵥ r) ⬝ᵥ Uᵀ *ᵥ r) / _ = _
    rw [hu,div_self ha.ne']
  have h₁ : (∑ i, w i*x i) = (r ⬝ᵥ F *ᵥ r)/(r ⬝ᵥ r) := by
    rw [← hu r (F *ᵥ r), he]
    change _ = (v ⬝ᵥ diagonal x *ᵥ v) / _
    rw [dotProduct,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; unfold w; ring
  have h₂ : (∑ i, w i*x i^2) = ((F *ᵥ r) ⬝ᵥ F *ᵥ r)/(r ⬝ᵥ r) := by
    rw [← hu (F *ᵥ r) (F *ᵥ r), he, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; unfold w; ring
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hne : 0 < ∑ l, w l*x l^2 := h₂.symm ▸ div_pos hb ha
  have hxl := fun l => hi l (mem_univ l)
  have hxu := fun l => hj l (mem_univ l)
  have hx (l : n) : 0 < x l := h.eigenvalues_pos l
  have hp := pow_pos (add_pos (hx i) (hx j)) 2
  refine ⟨i,j,hxl,hxu,?_,?_⟩
  · rw [spectral_sum _ h,le_div_iff₀ hp]
    exact endpoint x hx i j
  have f := moment_bound x w (x i) (x j) hw hs hxl hxu
  have h₂' := mul_le_mul_of_nonneg_left f (show 0 ≤ 4*x i*x j by
    exact (mul_pos (mul_pos (by norm_num) (hx i)) (hx j)).le)
  have hspectral : 4*x i*x j/(x i+x j)^2 ≤ (∑ l, w l*x l)^2 / (∑ l, w l*x l^2) := by
    rw [div_le_div_iff₀ hp hne]
    nlinarith only [h₂',sq_nonneg ((x i+x j)*(∑ l, w l*x l)-2*x i*x j)]
  rw [h₁,h₂] at hspectral
  exact hspectral.trans_eq (by field_simp)

theorem kappa (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    4*a*b/(a+b)^2 = 4*(b/a)/(1+b/a)^2 := by
  field_simp

theorem equality_case :
    let F := diagonal (![1/2,3/2] : Fin 2 → ℝ)
    let r := (![Real.sqrt 3,1] : Fin 2 → ℝ)
    F.PosDef ∧ r ≠ 0 ∧
    Real.exp (-defect F) = 4*3/(1+3:ℝ)^2 ∧
    4*3/(1+3:ℝ)^2 = (r ⬝ᵥ F *ᵥ r)^2 / ((r ⬝ᵥ r) * ((F *ᵥ r) ⬝ᵥ F *ᵥ r)) := by
  dsimp only
  refine ⟨Matrix.PosDef.diagonal ?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro h
    have he := congrFun h 1
    norm_num at he
  · have he : -(defect (diagonal (![1/2,3/2] : Fin 2 → ℝ))) = Real.log (3/4) := by
      norm_num [defect,det_diagonal,Fin.prod_univ_two,Fin.sum_univ_two]
    rw [he,Real.exp_log (by norm_num)]
    norm_num
  · have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have ht : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq,hs]
    have ht1 : Real.sqrt 3 * (1/2 * Real.sqrt 3) = 3/2 := by linarith
    have ht2 : 1/2 * Real.sqrt 3 * (1/2 * Real.sqrt 3) = 3/4 := by linarith
    norm_num [dotProduct,Fin.sum_univ_two,Matrix.mulVec_diagonal,ht,ht1,ht2]
end OSG.Certificate
