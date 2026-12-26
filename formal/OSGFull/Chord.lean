import OSGFull.SquareRoot
import OSGFull.Chart
import OSGFull.Minimum
noncomputable section
open Matrix Set OSG.Flow
namespace OSG.Chord
variable {n : Type} [Fintype n] [DecidableEq n]

def len (x : X n) := Real.sqrt (x ⬝ᵥ x)
def distance (H : Matrix n n ℝ) (x : X n) := Real.sqrt (x ⬝ᵥ H *ᵥ x)
def step (H : Matrix n n ℝ) (F : X n → ℝ) (x : X n) := x-H⁻¹ *ᵥ row F x
def opBound (B : Matrix n n ℝ) (k : ℝ) := 0 ≤ k ∧ ∀ x : X n, len (B *ᵥ x) ≤ k*len x

omit [DecidableEq n] in
theorem holder (x y : X n) : x ⬝ᵥ y ≤ len x * len y := by
  simpa only [len,dotProduct,sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y

omit [DecidableEq n] in
theorem distance_scale (H : Matrix n n ℝ) (x : X n) (r : ℝ) :
    distance H (r • x) = |r| * distance H x := by
  rw [distance,distance,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

omit [DecidableEq n] in
theorem whiten (H R : Matrix n n ℝ) (hs : Rᵀ=R) (hr : R*R=H) (x : X n) :
    len (R *ᵥ x) = distance H x := by
  rw [len,distance,dotProduct_mulVec,← mulVec_transpose,hs,mulVec_mulVec,hr,dotProduct_comm]

theorem comparison (H R B : Matrix n n ℝ) (hs : Rᵀ=R) (hr : R*R=H)
    (hi : R.PosDef) (k : ℝ) (hk : opBound (R⁻¹*(B-H)*R⁻¹) k) (u v : X n) :
    u ⬝ᵥ (H-B) *ᵥ v ≤ distance H u * (k*distance H v) := by
  have he : (-R *ᵥ u) ⬝ᵥ (R⁻¹*(B-H)*R⁻¹) *ᵥ (R *ᵥ v) = u ⬝ᵥ (H-B) *ᵥ v := by
    rw [← mulVec_mulVec,invert_times R hi.isUnit,← mulVec_mulVec,Matrix.neg_mulVec,neg_dotProduct,
      dotProduct_mulVec,← mulVec_transpose,transpose_nonsing_inv,hs,invert_times R hi.isUnit,
      Matrix.sub_mulVec,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub]
    ring
  have hu : len (-R *ᵥ u) = distance H u := by
    rw [Matrix.neg_mulVec,← whiten H R hs hr]
    simp [len]
  rw [← he,← whiten H R hs hr v,← hu]
  exact (holder _ _).trans (mul_le_mul_of_nonneg_left (hk.2 _) (Real.sqrt_nonneg _))

theorem contraction (H R : Matrix n n ℝ) (F : X n → ℝ) (p x : X n) (k : ℝ)
    (hp : H.PosDef) (hr : R.PosDef) (hs : Rᵀ=R) (he : R*R=H)
    (hf : ∀ y, distance H (y-p) ≤ distance H p → ContDiffAt ℝ 2 F y)
    (hz : row F p = 0)
    (hm : ∀ y, distance H (y-p) ≤ distance H p →
      opBound (R⁻¹*(J (row F) y-H)*R⁻¹) k)
    (hx : distance H (x-p) ≤ distance H p) :
    distance H (step H F x-p) ≤ k * distance H (x-p) := by
  let d := x-p
  let u := step H F x-p
  let y := fun t : ℝ => p+t • d
  let e := fun t => u ⬝ᵥ (H *ᵥ (y t-p) - row F (y t))
  let v := fun t => u ⬝ᵥ (H - J (row F) (y t)) *ᵥ d
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) : distance H (y t-p) ≤ distance H p := by
    rw [show y t-p=t • d by simp [y],distance_scale,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans hx
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt e (v t) t := by
    have hy : HasDerivAt y d t := by simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add p
    have hdg : DifferentiableAt ℝ (row F) (y t) := by
      have hg := ((hf _ (hb t ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact differentiableAt_pi.mpr fun i => hg.clm_apply (differentiableAt_const _)
    have hg : HasDerivAt (fun r => row F (y r)) (J (row F) (y t) *ᵥ d) t := by
      rw [applied_J _ _ _ hdg]
      exact hdg.hasFDerivAt.comp_hasDerivAt t hy
    have hl : HasDerivAt (fun r => H *ᵥ (y r-p)) (H *ᵥ d) t := by
      exact H.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hy.sub_const p)
    unfold v
    rw [Matrix.sub_mulVec]
    have hc := Curvature.pairing (fun _ => u) (fun r => H *ᵥ (y r-p)-row F (y r)) 0 _
      t (fun i => hasDerivAt_const t (u i)) (hasDerivAt_pi.mp (hl.sub hg))
    simpa only [zero_dotProduct,zero_add] using hc
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope e v zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h0 : e 0=0 := by simp [e,y,hz]
  have h1 : e 1=u ⬝ᵥ H *ᵥ u := by
    have hy : y 1 = x := by simp [y,d]
    have hu : H *ᵥ u = H *ᵥ (x-p) - row F x := by
      unfold u step
      rw [sub_right_comm,mulVec_sub,mulVec_mulVec,mul_nonsing_inv H
        ((isUnit_iff_isUnit_det _).mp hp.isUnit),one_mulVec]
    unfold e
    rw [hy,hu]
  have hm' := hm _ (hb t (Ioo_subset_Icc_self ht))
  have hv : v t ≤ distance H u * (k*distance H d) := comparison H R _ hs he hr k hm' _ _
  rw [ht',h0,h1,sub_zero,sub_zero,div_one] at hv
  have hpos : 0 ≤ u ⬝ᵥ H *ᵥ u := by simpa using hp.posSemidef.dotProduct_mulVec_nonneg u
  have hsq : distance H u ^ 2 = u ⬝ᵥ H *ᵥ u := Real.sq_sqrt hpos
  change distance H u ≤ k * distance H d
  rcases (Real.sqrt_nonneg (u ⬝ᵥ H *ᵥ u)).eq_or_lt with hz'|hp'
  · exact hz'.symm.le.trans (mul_nonneg hm'.1 (Real.sqrt_nonneg _))
  · apply le_of_mul_le_mul_left _ hp'
    exact (sq (distance H u)).symm.le.trans (hsq.le.trans hv)

theorem order (H : Matrix n n ℝ) (F : X n → ℝ) (p : X n) (k : ℝ)
    (hp : H.PosDef) (hk : k < 1)
    (hf : ∀ y, distance H (y-p) ≤ distance H p → ContDiffAt ℝ 2 F y)
    (hz : row F p = 0)
    (hm : let R := (Dual.root H hp).choose
          ∀ y, distance H (y-p) ≤ distance H p → opBound (R⁻¹*(J (row F) y-H)*R⁻¹) k) :
    let a := distance H p
    let err := fun j => distance H ((step H F)^[j] 0 - p)
    (∀ j : ℕ, err j ≤ k^j*a ∧ err j ≤ a) ∧
    ∀ C : ℝ, k ≤ C*a → err 2 ≤ C^2*a^3 ∧ err 3 ≤ C^3*a^4 := by
  let R := (Dual.root H hp).choose
  obtain ⟨hr,hs,he⟩ := (Dual.root H hp).choose_spec
  let a := distance H p
  let err := fun j => distance H ((step H F)^[j] 0 - p)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have kn : 0 ≤ k := (hm p (by simp [distance])).1
  have h (j : ℕ) : err j ≤ k^j*a ∧ err j ≤ a := by
    induction j with
    | zero =>
      have h0 : err 0 = a := by
        change distance H (0-p) = distance H p
        simp [distance,Matrix.mulVec_neg]
      simp [h0]
    | succ j ih =>
      have hu : err (j+1) ≤ k*err j := by
        unfold err
        rw [Function.iterate_succ_apply']
        exact contraction H R F _ _ _ hp hr hs he hf hz hm ih.2
      refine ⟨hu.trans ?_,hu.trans ?_⟩
      · rw [pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.1 kn
      · exact (mul_le_mul_of_nonneg_left ih.2 kn).trans (mul_le_of_le_one_left ha hk.le)
  refine ⟨h,fun C hc => ?_⟩
  have bound (j : ℕ) : err j ≤ C^j*a^(j+1) := by
    refine (h j).1.trans ?_
    rw [pow_succ,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kn hc j) ha
  exact ⟨bound 2,bound 3⟩
end OSG.Chord
