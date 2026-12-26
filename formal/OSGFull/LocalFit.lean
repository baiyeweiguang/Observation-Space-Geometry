import OSGFull.LocalBranch
open Matrix Module OSG.Flow
noncomputable section
namespace OSG.LocalFamily
variable {m n k : Type} [Fintype m] [Fintype n] [DecidableEq n]

def fit (J : Matrix m n ℝ) (r : m → ℝ) :=
  -(J *ᵥ ((Jᵀ*J)⁻¹ *ᵥ (Jᵀ *ᵥ r)))

theorem projection_fit (J : Matrix m n ℝ) (r : m → ℝ)
    (hi : Function.Injective J.mulVec) :
    let g := fit J r
    g ∈ Set.range J.mulVec ∧ Jᵀ *ᵥ (r+g) = 0 ∧
    ∀ w ∈ Set.range J.mulVec, w ≠ g → (r+g) ⬝ᵥ (r+g) < (r+w) ⬝ᵥ (r+w) := by
  classical
  let H := Jᵀ*J
  let d := -(H⁻¹ *ᵥ (Jᵀ *ᵥ r))
  let g := fit J r
  have he : J *ᵥ d = g := Matrix.mulVec_neg _ _
  have hp : H.PosDef := by
    simpa [H] using (Matrix.PosDef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same hi
  have hz : Jᵀ *ᵥ (r+g) = 0 := by
    rw [mulVec_add,← he,mulVec_mulVec]
    change _ + H *ᵥ -(H⁻¹ *ᵥ _) = 0
    rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv H ((isUnit_iff_isUnit_det _).mp hp.isUnit),
      one_mulVec,add_neg_cancel]
  refine ⟨⟨d,he⟩,hz,?_⟩
  rintro _ ⟨u,rfl⟩ hne
  let p := J *ᵥ u - g
  have hn : p ≠ 0 := sub_ne_zero.mpr hne
  have hp' : 0 < p ⬝ᵥ p := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (p i))
    exact fun e => hn (dotProduct_self_eq_zero.mp e.symm)
  have ho : (r+g) ⬝ᵥ p = 0 := by
    rw [show p = J *ᵥ (u-d) by rw [mulVec_sub,he],dotProduct_mulVec,← mulVec_transpose,hz,zero_dotProduct]
  change (r+g) ⬝ᵥ (r+g) < _
  rw [show r + J *ᵥ u = (r+g)+p by unfold p;abel,add_dotProduct (r+g) p,dotProduct_add (r+g) (r+g) p,dotProduct_add p (r+g) p,
    dotProduct_comm p (r+g),ho]
  linarith

theorem coordinate_fit (J : Matrix m n ℝ) (C : Matrix n n ℝ) (r : m → ℝ)
    (hi : Function.Injective J.mulVec) (hc : IsUnit C) :
    fit (J*C) r = fit J r := by
  have h1 : Function.Injective (J*C).mulVec := by
    intro a b he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    exact mulVec_injective_of_isUnit hc (hi he)
  obtain ⟨⟨x,hx⟩,_,hJ⟩ := projection_fit J r hi
  obtain ⟨⟨y,hy⟩,_,hK⟩ := projection_fit (J*C) r h1
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hc x
  by_contra h
  exact (hJ _ ⟨C *ᵥ y,by rw [mulVec_mulVec,hy]⟩ h).not_ge
    (hK _ ⟨z,by rw [← mulVec_mulVec,hz,hx]⟩ (Ne.symm h)).le

theorem residual_span [Fintype k] [DecidableEq m] (h : X n → X m) (a : X n)
    (c : X m → X k) (r : X m)
    (hd : DifferentiableAt ℝ h a) (hi : Function.Injective (fderiv ℝ h a))
    (hc : DifferentiableAt ℝ c (h a)) (hs : Defines h a c) :
    ∃ w : X k, r + fit (J h a) r = (J c (h a))ᵀ *ᵥ w := by
  classical
  let M := J h a
  let p := r + fit M r
  let N := (fderiv ℝ c (h a)).toLinearMap
  have hj : Function.Injective M.mulVec := by
    intro v u he
    rw [show M = J h a by rfl,applied_J _ _ _ hd,applied_J _ _ _ hd] at he
    exact hi he
  have hz : Mᵀ *ᵥ p = 0 := (projection_fit M r hj).2.1
  let φ : Dual ℝ (X m) :=
    { toFun := fun v => p ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hf : φ ∈ LinearMap.range N.dualMap := by
    rw [show LinearMap.range N.dualMap = _ from hs.2.2.2,Submodule.mem_dualAnnihilator]
    rintro _ ⟨u,rfl⟩
    change p ⬝ᵥ fderiv ℝ h a u = 0
    rw [← applied_J _ _ _ hd,dotProduct_mulVec,← mulVec_transpose,hz,zero_dotProduct]
  obtain ⟨l,hl⟩ := hf
  let w : X k := fun j => l (Pi.single j 1)
  have hw (v : X k) : l v = w ⬝ᵥ v := by
    have he : ∑ j, v j • (Pi.single j 1 : X k) = v := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      l v = l (∑ j, v j • (Pi.single j 1 : X k)) := congrArg l he.symm
      _ = w ⬝ᵥ v := by simp [map_sum,w,dotProduct,mul_comm]
  refine ⟨w,?_⟩
  funext i
  change p i = _
  have hh : l (N (Pi.single i 1)) = p ⬝ᵥ Pi.single i 1 := DFunLike.congr_fun hl _
  rw [hw,dotProduct_single_one] at hh
  rw [← hh,show N (Pi.single i 1) = J c (h a) *ᵥ Pi.single i 1 from (applied_J _ _ _ hc).symm,
    dotProduct_mulVec,dotProduct_single_one,mulVec_transpose]
open Filter
open scoped Topology
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem calibrated_fit (s : X n → Model A B) (a : X n) (l : Covectors A B)
    (hs : ContDiffAt ℝ 1 s a) (hi : Function.Injective (fderiv ℝ s a))
    (dim : Fintype.card n + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ᶠ x in 𝓝 a, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = P (s a) (.inl 0) 2)
    (hp : valid (samples (s a)))
    (ht : Tests (picture (samples (s a))) (cropAll (logZ (samples (s a)))) l) :
    let h := picture ∘ samples ∘ s
    let M := J h a
    ∃ c : Row A B → OSG.Four.Pixel → ℝ, Defines h a (equations c) ∧
      (∀ r, Eqn (h a) (cropAll (logZ (samples (s a)))) r (c r)) ∧
      ∀ r : Image A B, (∃ w, r + fit M r = (J (equations c) (h a))ᵀ *ᵥ w) ∧
        (∀ C : Matrix n n ℝ, IsUnit C → fit (M*C) r = fit M r) ∧
        fit M r ∈ Set.range M.mulVec ∧ Mᵀ *ᵥ (r+fit M r) = 0 ∧
        ∀ g ∈ Set.range M.mulVec, g ≠ fit M r →
          (r+fit M r) ⬝ᵥ (r+fit M r) < (r+g) ⬝ᵥ (r+g) := by
  let h := picture ∘ samples ∘ s
  obtain ⟨hj,c,hc,hg,hd⟩ := branch s a l hs hi (by rw [Module.finrank_pi]; exact dim) hf hp ht
  have hh : DifferentiableAt ℝ h a :=
    ((projection hp).1.comp a (smooth_samples.contDiffAt.comp a hs)).differentiableAt le_rfl
  have hu : Function.Injective (J h a).mulVec := by
    intro x y e
    rw [applied_J _ _ _ hh,applied_J _ _ _ hh] at e
    exact hj e
  refine ⟨c,hd,hc,fun r => ⟨?_,fun C hC => coordinate_fit _ C r hu hC,projection_fit _ r hu⟩⟩
  exact residual_span h a (equations c) r hh hj (hg.differentiableAt (by simp)) hd

end OSG.LocalFamily
