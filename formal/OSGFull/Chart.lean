import OSGFull.Acceleration
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
variable {f : X n → X m} {ψ : X n → X n} {q : X n}

theorem applied_J (f : X n → X m) (q d : X n) (h : DifferentiableAt ℝ f q) :
    J f q *ᵥ d = fderiv ℝ f q d := by
  funext j
  change row (fun z => f z j) q ⬝ᵥ d = _
  rw [row_dot]
  exact DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => ℝ) j).hasFDerivAt.comp
      q h.hasFDerivAt).fderiv d


theorem chart_J (hf : DifferentiableAt ℝ f (ψ q)) (hp : DifferentiableAt ℝ ψ q) :
    J (f ∘ ψ) q = J f (ψ q) * J ψ q := by
  apply Matrix.mulVec_injective
  funext d
  rw [applied_J _ _ _ (hf.comp q hp),← mulVec_mulVec,applied_J _ _ _ hp,applied_J _ _ _ hf,
      fderiv_comp q hf hp]
  rfl

variable {a : ℝ × X n}
theorem smoothJ₂ (hf : ContDiffAt ℝ 2 f a.2) (j : m) (i : n) :
    ContDiffAt ℝ 1 (fun z => J f z j i) a.2 := by
  have h : ContDiffAt ℝ 2 (fun z => f z j) a.2 := contDiffAt_pi.mp hf j
  exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem smoothG₂ (hf : ContDiffAt ℝ 2 f a.2) (y v : X m) :
    ContDiffAt ℝ 1 (G f y v) a := by
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ 1 (fun p : ℝ × X n => ∑ j, J f p.2 j i *
    (f p.2 j - (y j + p.1 * v j))) a
  apply ContDiffAt.sum
  intro j _
  exact ((smoothJ₂ (a := a) hf j i).comp a contDiffAt_snd).mul
    ((((contDiffAt_pi.mp hf j).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).comp a
      contDiffAt_snd).sub (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)))

theorem chains₂ {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : HasDerivAt x d t) :
    (∀ j, HasDerivAt (fun u => f (x u) j) ((J f (x t) *ᵥ d) j) t) ∧
    (∀ j i, HasDerivAt (fun u => J f (x u) j i) ((K f (x t) j *ᵥ d) i) t) := by
  constructor
  · intro j
    change HasDerivAt _ (row (fun z => f z j) (x t) ⬝ᵥ d) _
    rw [row_dot]
    exact ((contDiffAt_pi.mp hf j).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  · intro j i
    change HasDerivAt _ (row (fun z => J f z j i) (x t) ⬝ᵥ d) _
    rw [row_dot]
    exact ((smoothJ₂ (a := (t,x t)) hf j i).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx

theorem law₂ {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : HasDerivAt x d t) (y v : X m) (i : n) :
    HasDerivAt (fun u => G f y v (u,x u) i)
      ((A f y v (t,x t) *ᵥ d) i - b f v (x t) i) t := by
  obtain ⟨hz,hJ⟩ := chains₂ hf hx
  exact Path.dynamics (fun u => J f (x u)) (f ∘ x) y v (K f (x t)) t d hz hJ i

theorem pullback_gradient (hf : DifferentiableAt ℝ f (ψ q)) (hp : DifferentiableAt ℝ ψ q)
    (t : ℝ) (y v : X m) :
    G (f ∘ ψ) y v (t,q) = (J ψ q)ᵀ *ᵥ G f y v (t,ψ q) ∧
    b (f ∘ ψ) v q = (J ψ q)ᵀ *ᵥ b f v (ψ q) := by
  simp only [G,b,chart_J hf hp,transpose_mul,← mulVec_mulVec,Function.comp_apply,and_self]

theorem chart_hessian (y v : X m) (t : ℝ) (hf : ContDiffAt ℝ 2 f (ψ q))
    (hp : ContDiffAt ℝ 2 ψ q) (hg : G f y v (t,ψ q) = 0) :
    A (f ∘ ψ) y v (t,q) = (J ψ q)ᵀ * A f y v (t,ψ q) * J ψ q := by
  have hf' := hf.differentiableAt (by norm_num)
  have hp' := hp.differentiableAt (by norm_num)
  have hb := (pullback_gradient hf' hp' t y v).2
  apply Matrix.mulVec_injective
  funext d
  let x := fun r : ℝ => q + (r-t) • d
  have hq : x t = q := by simp [x]
  have hx : HasDerivAt x d t := by
    simpa only [one_smul] using ((((hasDerivAt_id' t).sub_const t).smul_const d).const_add q)
  have hz : HasDerivAt (ψ ∘ x) (J ψ q *ᵥ d) t := by
    rw [applied_J ψ q d hp']
    exact hp'.hasFDerivAt.comp_hasDerivAt_of_eq t hx hq.symm
  have hj := (chains₂ (f := ψ) (by rwa [hq]) hx).2
  have ht : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ f (ψ (x r)) ∧ DifferentiableAt ℝ ψ (x r) := by
    have ha : ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ f (ψ z) ∧ DifferentiableAt ℝ ψ z := by
      filter_upwards [hp.continuousAt.eventually (hf.eventually (by norm_num)),hp.eventually (by norm_num)]
        with z h1 h2
      exact ⟨h1.differentiableAt (by norm_num),h2.differentiableAt (by norm_num)⟩
    rw [← hq] at ha
    exact hx.continuousAt.eventually ha
  funext i
  have h1 := law₂ (f := f ∘ ψ) (by rw [hq];exact hf.comp q hp) hx y v i
  have h2 := Curvature.pairing (fun r j => J ψ (x r) j i) (fun r => G f y v (r,ψ (x r)))
    (fun j => (K ψ (x t) j *ᵥ d) i)
    (A f y v (t,ψ (x t)) *ᵥ (J ψ q *ᵥ d) - b f v (ψ (x t))) t
    (fun j => hj j i) (fun j => law₂ (f := f) (by rw [Function.comp_apply,hq];exact hf) hz y v j)
  have e := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [ht] with r h
    exact congrFun (pullback_gradient h.1 h.2 r y v).1 i))
  simp only [hq,hg,dotProduct_zero,zero_add,hb] at e
  change _ - _ = ((J ψ q)ᵀ *ᵥ (A f y v (t,ψ q) *ᵥ (J ψ q *ᵥ d) - b f v (ψ q))) i at e
  rw [mulVec_sub,Pi.sub_apply] at e
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact sub_left_inj.mp e

theorem stationary_coordinates (y v : X m) (t : ℝ) (hf : ContDiffAt ℝ 2 f (ψ q))
    (hp : ContDiffAt ℝ 2 ψ q) (hg : G f y v (t,ψ q) = 0)
    (ha : (A f y v (t,ψ q)).PosDef) (hr : IsUnit (J ψ q)) :
    let R := J ψ q
    let W := A f y v (t,ψ q)
    let c := b f v (ψ q)
    let U := A (f ∘ ψ) y v (t,q)
    let d := b (f ∘ ψ) v q
    U = Rᵀ * W * R ∧ d = Rᵀ *ᵥ c ∧
      R *ᵥ U⁻¹ *ᵥ d = W⁻¹ *ᵥ c ∧ d ⬝ᵥ U⁻¹ *ᵥ d = c ⬝ᵥ W⁻¹ *ᵥ c := by
  have hb := (pullback_gradient (hf.differentiableAt (by norm_num))
    (hp.differentiableAt (by norm_num)) t y v).2
  have he := chart_hessian y v t hf hp hg
  refine ⟨he,hb,?_⟩
  rw [he,hb]
  exact congruence _ _ _ ha hr
end OSG.Flow
