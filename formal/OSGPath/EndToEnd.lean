import Mathlib.Data.Real.StarOrdered
import OSGPath.Flow
import OSGPath.Certificate
open Matrix Filter
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

def red (C T : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ) :=
  Tᵀ * (C - B * D⁻¹ * Bᵀ) * T
def rhs (T : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ) (c : X n) (a : X k) :=
  Tᵀ *ᵥ (c - B *ᵥ (D⁻¹ *ᵥ a))

theorem eliminate (C T : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ)
    (c : X n) (a : X k) (d : X (n ⊕ k)) (hD : D.PosDef) (hT : IsUnit T)
    (hd : fromBlocks C B Bᵀ D *ᵥ d = Sum.elim c a) :
    let q := T⁻¹ *ᵥ (d ∘ Sum.inl)
    let h := rhs T B D c a
    red C T B D *ᵥ q = h ∧
    (Sum.elim c a) ⬝ᵥ d = a ⬝ᵥ D⁻¹ *ᵥ a + h ⬝ᵥ q := by
  let x := d ∘ Sum.inl
  let p := d ∘ Sum.inr
  rw [Matrix.fromBlocks_mulVec] at hd
  have hc : C *ᵥ x + B *ᵥ p = c := funext fun i => congrFun hd (Sum.inl i)
  have ha : Bᵀ *ᵥ x + D *ᵥ p = a := funext fun i => congrFun hd (Sum.inr i)
  have hp : D *ᵥ p = a - Bᵀ *ᵥ x := eq_sub_of_add_eq' ha
  have detD := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have he : D⁻¹ *ᵥ a - D⁻¹ *ᵥ Bᵀ *ᵥ x = p := by
    rw [← mulVec_sub,← hp,mulVec_mulVec,Matrix.nonsing_inv_mul D detD,one_mulVec]
  have h0 : D *ᵥ D⁻¹ *ᵥ a = a := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv D detD,one_mulVec]
  have ht : T *ᵥ T⁻¹ *ᵥ x = x := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT),one_mulVec]
  have hs : (C - B * D⁻¹ * Bᵀ) *ᵥ x = c - B *ᵥ D⁻¹ *ᵥ a := by
    rw [← hc, ← he, mulVec_sub B, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    abel
  have hsum : Sum.elim c a ⬝ᵥ d = c ⬝ᵥ x + a ⬝ᵥ p := by
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    rfl
  have sy : Dᵀ = D := by simpa using hD.isHermitian.eq
  change red C T B D *ᵥ (T⁻¹ *ᵥ x) = _ ∧ _ = _ + _ ⬝ᵥ (T⁻¹ *ᵥ x)
  constructor
  · rw [red, ← mulVec_mulVec, ht, ← mulVec_mulVec,hs]
    rfl
  · rw [hsum,Query.private_energy B D c x a p _ sy h0 hp, rhs,
      mulVec_transpose, ← dotProduct_mulVec, ht]

def beta (S M : Matrix n n ℝ) (e : X n) :=
  (M *ᵥ e ⬝ᵥ e) / (M *ᵥ e ⬝ᵥ S *ᵥ (M *ᵥ e))
def gap (S : Matrix n n ℝ) (q w : X n) := (q-w) ⬝ᵥ S *ᵥ (q-w)
def gain (S M : Matrix n n ℝ) (h w : X n) (t : ℝ) :=
  Query.score S h (w + t • (M *ᵥ (h - S *ᵥ w))) - Query.score S h w

theorem optimize [Nonempty n] (S M R : Matrix n n ℝ) (h q w : X n)
    (hs : S.PosDef) (hm : M.PosDef) (hr : IsUnit R) (hf : Rᵀ * R = S)
    (hq : S *ᵥ q = h) (he : h - S *ᵥ w ≠ 0) :
    let e := h - S *ᵥ w
    let t := beta S M e
    (∀ r, gain S M h w r ≤ gain S M h w t) ∧
    0 < gap S q w ∧
    Real.exp (-Certificate.defect (M*S)) ≤ gain S M h w t / gap S q w := by
  let e := h - S *ᵥ w
  let z := q - w
  have hsz : S *ᵥ z = e := by rw [show z = q-w from rfl,mulVec_sub,hq]
  have hn : z ≠ 0 := by intro hz; apply he; change e = 0; rw [← hsz,hz,mulVec_zero]
  have hM : M *ᵥ e ≠ 0 := by
    intro hMe
    apply he
    exact Matrix.mulVec_injective_of_isUnit hm.isUnit (hMe.trans (mulVec_zero M).symm)
  have hF : (R*M*Rᵀ).PosDef := by
    have hi : Function.Injective (fun v => v ᵥ* R) := by
      simpa only [mulVec_transpose] using
        (show Function.Injective (fun v => Rᵀ *ᵥ v) from
          Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
            (by rw [Matrix.det_transpose];exact (Matrix.isUnit_iff_isUnit_det _).mp hr)))
    simpa using hm.mul_mul_conjTranspose_same (B := R) hi
  have hnR : R *ᵥ z ≠ 0 := by
    intro hh
    exact hn (Matrix.mulVec_injective_of_isUnit hr (hh.trans (mulVec_zero R).symm))
  have heR : Rᵀ *ᵥ R *ᵥ z = e := by rw [mulVec_mulVec,hf,hsz]
  have hc := Certificate.reduced_certificate R M hF z (R *ᵥ z) e hnR rfl heR
  rw [hf] at hc
  refine ⟨fun r => sub_le_sub (Query.best_line S h w (M *ᵥ e) hs hM r).2 (le_refl _),?_,?_⟩
  · simpa [gap,z] using hs.dotProduct_mulVec_pos hn
  · have eq := (Query.best_line S h w (M *ᵥ e) hs hM 0).1
    change gain S M h w (beta S M e) = (M *ᵥ e ⬝ᵥ e)^2 / _ at eq
    change _ ≤ gain S M h w (beta S M e) / (z ⬝ᵥ S *ᵥ z)
    rw [eq,hsz,dotProduct_comm z e,dotProduct_comm (M *ᵥ e) e]
    convert hc using 1
    ring

/-- The partial derivatives, the branch, its derivative, reduced right hand
side, private energy, shortfall and line gain are all constructed here.
The factorizations are descriptions of the input matrices at a single point. -/
theorem path_to_gain [Nonempty n]
    (f : X (n ⊕ k) → X m) (y v : X m) (u : ℝ × X (n ⊕ k))
    (C T R M : Matrix n n ℝ) (B : Matrix n k ℝ) (D : Matrix k k ℝ)
    (c : X n) (a : X k)
    (hf : ContDiffAt ℝ 4 f u.2) (hg : G f y v u = 0) (hA : (A f y v u).PosDef)
    (hb : b f v u.2 = Sum.elim c a)
    (hblock : A f y v u = fromBlocks C B Bᵀ D)
    (hD : D.PosDef) (hT : IsUnit T)
    (hR : IsUnit R) (hfac : Rᵀ * R = red C T B D) (hM : M.PosDef) :
    let S := red C T B D
    let h := rhs T B D c a
    ∃ x : ℝ → X (n ⊕ k), x u.1 = u.2 ∧ ContDiffAt ℝ 3 x u.1 ∧
      (∀ᶠ t in 𝓝 u.1, G f y v (t,x t) = 0) ∧
      (∀ᶠ p in 𝓝 u, G f y v p = 0 → x p.1 = p.2) ∧
      A f y v u *ᵥ deriv x u.1 = b f v u.2 ∧
      (let q := T⁻¹ *ᵥ (deriv x u.1 ∘ Sum.inl)
       S *ᵥ q = h ∧ ∀ w : X n,
        HasDerivAt (Path.finalLoss (f ∘ x) y v)
          (-((1-u.1)*(a ⬝ᵥ D⁻¹ *ᵥ a + Query.score S h w + gap S q w))) u.1 ∧
        (let e := h - S *ᵥ w
         let t := beta S M e
         e ≠ 0 → (∀ r, gain S M h w r ≤ gain S M h w t) ∧
           0 < gap S q w ∧
           Real.exp (-Certificate.defect (M*S)) ≤ gain S M h w t / gap S q w)) := by
  obtain ⟨x,hx,hc,hs,hu,hd,hl⟩ := regular hf y v hg hA
  refine ⟨x,hx,hc,hs,hu,hd,?_⟩
  have hr := eliminate C T B D c a (deriv x u.1) hD hT (by rwa [← hb,← hblock])
  have hS : (red C T B D).PosDef := by
    rw [← hfac]
    simpa using (Matrix.PosDef.one (n := n) (R := ℝ)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hR)
  refine ⟨hr.1,fun w => ⟨?_,fun he => optimize _ _ _ _ _ w hS hM hR hfac hr.1 he⟩⟩
  have hsym : (red C T B D)ᵀ = red C T B D := by simpa using hS.isHermitian.eq
  have e := Query.shortfall _ _ w _ hsym hr.1
  rw [hd,hb,dotProduct_comm,hr.2,e,← add_assoc] at hl
  exact hl
end OSG.Flow
