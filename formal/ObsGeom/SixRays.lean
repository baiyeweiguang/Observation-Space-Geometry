import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Six rays, in an orthonormal basis. Only the orientation is forced.
No assumption on the baseline or positions of the cameras. -/
noncomputable section
namespace ObsGeom
open Matrix
def axis3 (i : Fin 3) : V3 := Pi.single i 1

theorem dot_nonzero3 (v : V3) (h : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rw [dotProduct,Fin.sum_univ_three]
  by_contra! hn
  apply h
  have a : v 0 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
  have b : v 1 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
  have c : v 2 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  funext i; fin_cases i <;> simp [a,b,c]

theorem perpendicular3 (v : V3) : ∃ x : V3, x ≠ 0 ∧ v ⬝ᵥ x = 0 := by
  by_cases h : v 0 = 0
  · exact ⟨axis3 0,fun he => by simpa [axis3] using congrFun he 0, by
      rw [axis3,dotProduct_single_one,h]⟩
  · exact ⟨![v 1,-v 0,0],fun he => h (by simpa using congrFun he 1),
      by simp [dotProduct,Fin.sum_univ_three]; ring⟩

theorem rank_one_rigid {R : M3} (hr : Proper R) {s : ℝ} (hs : 0 < s)
    (t v : V3) (h : ∀ j, R *ᵥ axis3 j = s • axis3 j + v j • t) : R = 1 := by
  have e (i j) : R i j = s * (if i=j then 1 else 0) + v j*t i := by
    simpa only [axis3,mulVec_single_one,col_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Pi.single_apply] using congrFun (h j) i
  have hm : R = s • (1:M3) + vecMulVec t v := by
    ext i j
    simp only [e,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      vecMulVec_apply,mul_comm (t i)]
  have act (x : V3) : R *ᵥ x = s • x + (v ⬝ᵥ x) • t := by
    rw [hm,add_mulVec,smul_mulVec,one_mulVec]
    congr 1
    funext i
    change (fun j => t i * v j) ⬝ᵥ x = (v ⬝ᵥ x) * t i
    rw [show (fun j => t i*v j) = (t i) • v by rfl,smul_dotProduct,smul_eq_mul,mul_comm]
  obtain ⟨x,hx,ho⟩ := perpendicular3 v
  have hn := proper_dot hr x x
  rw [act,ho,zero_smul,add_zero,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc] at hn
  have hu := mul_right_cancel₀ (dot_nonzero3 x hx).ne' (hn.trans (one_mul _).symm)
  have he : s = 1 := by nlinarith
  subst s
  have hd : R.det = 1 + v ⬝ᵥ t := by
    simp [det_fin_three,e,dotProduct,Fin.sum_univ_three]; ring
  have hvt : v ⬝ᵥ t = 0 := by linarith [hr.2]
  apply Matrix.mulVec_injective
  funext y
  rw [act,one_smul,one_mulVec]
  by_cases ht : t = 0
  · simp [ht]
  have hh := proper_dot hr t y
  rw [act,act,hvt,zero_smul,add_zero,one_smul,one_smul,dotProduct_add,
    dotProduct_smul,smul_eq_mul] at hh
  have hy : v ⬝ᵥ y = 0 := (mul_eq_zero.mp (show (v ⬝ᵥ y)*(t ⬝ᵥ t) = 0 by linarith)).resolve_right
    (dot_nonzero3 t ht).ne'
  rw [hy,zero_smul,add_zero]

def rayAlong (R : M3) (t d : V3) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ R *ᵥ d = a • d + b • t

theorem pair_off {R : M3} {t a b : V3} {i j k : Fin 3}
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (col : ∀ m, R *ᵥ axis3 m = a m • axis3 m + b m • t)
    (pair : rayAlong R t (axis3 i + axis3 j)) (h : a i ≠ a j) : t k = 0 ∧ t ≠ 0 := by
  obtain ⟨s,r,_,hr⟩ := pair
  rw [mulVec_add,col,col] at hr
  have hi := congrFun hr i
  have hj := congrFun hr j
  have hk := congrFun hr k
  simp [axis3,ij,Ne.symm ij,ki,kj] at hi hj hk
  have nd : b i + b j - r ≠ 0 := by
    intro he
    apply h
    have e : r = b i+b j := by linarith
    rw [e] at hi hj; linarith
  constructor
  · exact (mul_eq_zero.mp (show (b i+b j-r)*t k = 0 by linarith)).resolve_left nd
  · intro he
    simp [he] at hi hj
    exact h (by linarith)

theorem adjust_axis {t : V3} {i : Fin 3} (ht : t ≠ 0) (hz : ∀ j, j ≠ i → t j = 0)
    (a b s : ℝ) : ∃ c : ℝ, a • axis3 i + b • t = s • axis3 i + c • t := by
  have hi : t i ≠ 0 := by
    intro he
    apply ht; funext j; by_cases hj : j=i
    · rw [hj,he]; rfl
    exact hz j hj
  refine ⟨b+(a-s)/t i,?_⟩
  funext j; by_cases hj : j=i
  · subst j
    simp [axis3,add_mul,div_mul_cancel₀ _ hi]; ring
  simp [axis3,hj,hz j hj]

theorem six_rays {R : M3} {t : V3} (hr : Proper R)
    (one : ∀ i, rayAlong R t (axis3 i))
    (two : ∀ i j, i ≠ j → rayAlong R t (axis3 i + axis3 j)) : R = 1 := by
  unfold rayAlong at one
  choose a b ha col using one
  have h01 := pair_off (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    col (two _ _ (by decide))
  have h02 := pair_off (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
    col (two _ _ (by decide))
  have h12 := pair_off (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
    col (two _ _ (by decide))
  by_cases p : a 0 = a 1
  · by_cases q : a 0 = a 2
    · refine rank_one_rigid hr (ha 0) t b ?_
      intro j; rw [col]; fin_cases j <;> simp [← p,← q]
    have e := h02 q
    have f := h12 (p ▸ q)
    obtain ⟨c,hc⟩ := adjust_axis (i:=2) e.2 (by
      intro j hj; fin_cases j <;> simp_all) (a 2) (b 2) (a 0)
    refine rank_one_rigid hr (ha 0) t ![b 0,b 1,c] ?_
    intro j; rw [col]; fin_cases j <;> simp [← p,hc]
  have e := h01 p
  by_cases q : a 0 = a 2
  · have f := h12 (fun z => p (q.trans z.symm))
    obtain ⟨c,hc⟩ := adjust_axis (i:=1) e.2 (by
      intro j hj; fin_cases j <;> simp_all) (a 1) (b 1) (a 0)
    refine rank_one_rigid hr (ha 0) t ![b 0,c,b 2] ?_
    intro j; rw [col]; fin_cases j <;> simp [← q,hc]
  have f := h02 q
  have l : a 1 = a 2 := by
    by_contra h
    have g := h12 h
    apply e.2; funext j; fin_cases j
    · exact g.1
    · exact f.1
    · exact e.1
  obtain ⟨c,hc⟩ := adjust_axis (i:=0) e.2 (by
    intro j hj; fin_cases j <;> simp_all) (a 0) (b 0) (a 1)
  refine rank_one_rigid hr (ha 1) t ![c,b 1,b 2] ?_
  intro j; rw [col]; fin_cases j <;> simp [← l,hc]

def matchRay (R Q W : M3) (t d : V3) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ R *ᵥ (x • (W *ᵥ d)) + t = y • (Q *ᵥ (W *ᵥ d))

theorem match_along {R Q W : M3} {t d : V3} (hq : Proper Q) (hw : Proper W)
    (m : matchRay R Q W t d) :
    rayAlong (Wᵀ * Qᵀ * R * W) ((Wᵀ * Qᵀ) *ᵥ t) d := by
  obtain ⟨x,y,hx,hy,he⟩ := m
  have h := congrArg (fun a => (Wᵀ * Qᵀ) *ᵥ a) he
  simp only [mulVec_add,mulVec_smul,mulVec_mulVec,← Matrix.mul_assoc,
      Matrix.mul_assoc Wᵀ Qᵀ Q,hq.1,Matrix.mul_one,hw.1,one_mulVec] at h
  refine ⟨x⁻¹*y,-x⁻¹,mul_pos (inv_pos.mpr hx) hy,?_⟩
  rw [← smul_smul,neg_smul,← sub_eq_add_neg,← smul_sub,← eq_sub_iff_add_eq.mpr h,
    smul_smul,inv_mul_cancel₀ hx.ne',one_smul]

theorem six_matches {R Q W : M3} {t : V3} (hr : Proper R) (hq : Proper Q) (hw : Proper W)
    (single : ∀ i, matchRay R Q W t (axis3 i))
    (pairs : ∀ i j, i ≠ j → matchRay R Q W t (axis3 i + axis3 j)) : R = Q := by
  have u := six_rays
    (proper_product (proper_product (proper_product (proper_transpose hw)
      (proper_transpose hq)) hr) hw)
    (fun i => match_along hq hw (single i)) (fun i j h => match_along hq hw (pairs i j h))
  have v := congrArg (fun A => Q * W * A * Wᵀ) u
  have w : W * Wᵀ = 1 := Matrix.mul_eq_one_comm.mp hw.1
  have q : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hq.1
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc Q W Wᵀ,w,Matrix.mul_one,q,
    Matrix.one_mul,Matrix.mul_assoc R W Wᵀ] at v
  exact v

def rayBasis : M3 :=
  !![2/3,-1/3,-2/3; -1/3,2/3,-2/3; 2/3,2/3,1/3]

theorem basis_checked : Proper rayBasis ∧ (∀ i, 0 < (rayBasis *ᵥ axis3 i) 2) ∧
    ∀ i j, 0 < (rayBasis *ᵥ (axis3 i + axis3 j)) 2 := by
  have atTwo {T : Type} (a : T) (b : Fin 2 → T) : vecCons a b 2 = b 1 := rfl
  have h (i : Fin 3) : 0 < (rayBasis *ᵥ axis3 i) 2 := by
    fin_cases i <;> norm_num [axis3,rayBasis,mulVec_single_one,atTwo]
  refine ⟨⟨?_,?_⟩,h,fun i j => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rayBasis,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,atTwo]
  · norm_num [det_fin_three,rayBasis,atTwo]
  · rw [mulVec_add,Pi.add_apply]; exact add_pos (h i) (h j)
end ObsGeom
