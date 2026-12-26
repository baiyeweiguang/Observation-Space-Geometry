import OSGFull.Arc
open Matrix Filter Set
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

omit [DecidableEq n] in
theorem derivative_cont {x : ℝ → X n} {t : ℝ} (hx : ContDiffAt ℝ 3 x t) :
    ContinuousAt (deriv x) t :=
  ((hx.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).continuousAt

omit [DecidableEq k] in
theorem shared_cont {H : Set ℝ} {t : ℝ} {T : ℝ → Matrix n n ℝ}
    {x : ℝ → X (n ⊕ k)} (hx : ContDiffAt ℝ 3 x t) (ht : ContinuousWithinAt T H t)
    (hi : IsUnit (T t)) :
    ContinuousWithinAt (fun s => shared (deriv x s) (T s)) H t := by
  have hh : ContinuousAt (fun s => deriv x s ∘ Sum.inl) t := by
    exact continuousAt_pi.mpr (fun i => continuousAt_pi.mp (derivative_cont hx) (.inl i))
  exact mv_cont ((inv_cont (T t) hi).comp_continuousWithinAt (f := T) ht) hh.continuousWithinAt

theorem work_cont {t : ℝ} {x : ℝ → X n} {y v : X m} {f : X n → X m}
    (h : stationaryArc f y v x t) :
    ContinuousAt (fun s => (1-s) * (deriv x s ⬝ᵥ A f y v (s,x s) *ᵥ deriv x s)) t := by
  have hx := derivative_cont h.2.1
  have ha := A_cont y v h
  have hc : Continuous (fun p : ℝ × X n × Matrix n n ℝ =>
      (1-p.1) * (p.2.1 ⬝ᵥ p.2.2 *ᵥ p.2.1)) :=
    (continuous_const.sub continuous_fst).mul
      (continuous_snd.fst.dotProduct (continuous_snd.snd.matrix_mulVec continuous_snd.fst))
  exact hc.continuousAt.comp (f := fun s => (s,deriv x s,A f y v (s,x s)))
    (continuousAt_id.prodMk (hx.prodMk ha))

theorem path_fraction [Nonempty n] {f : X (n ⊕ k) → X m} {y v : X m}
    {x : ℝ → X (n ⊕ k)} {t : ℝ}
    (T M : Matrix n n ℝ) (w : X n)
    (hb : stationaryArc f y v x t) (hp : (A f y v (t,x t)).PosDef)
    (ht : IsUnit T) (hm : M.PosDef) :
    let W := A f y v (t,x t)
    let c := b f v (x t)
    let S := schur W T
    let h := load W T c
    let q := shared (deriv x t) T
    let e := h - S *ᵥ w
    let G := gap S q w
    let g := Query.score S h (improve S M h w) - Query.score S h w
    HasDerivAt (Path.finalLoss (f ∘ x) y v)
        (-((1-t)*(baseline W c + Query.score S h w + G))) t ∧
    (∃ R, IsUnit R ∧ Rᵀ * R = S) ∧
    (e ≠ 0 → (∀ r, gain S M h w r ≤ g) ∧ 0 < G ∧
     g/G = (e ⬝ᵥ M *ᵥ e)^2 / (((M *ᵥ e) ⬝ᵥ S *ᵥ M *ᵥ e)*(e ⬝ᵥ S⁻¹ *ᵥ e)) ∧
     ∀ R : Matrix n n ℝ, ∀ hr : IsUnit R, Rᵀ*R = S →
       let a := (filtered_positive R M hm hr).isHermitian.eigenvalues
       ∃ i j, (∀ l, a i ≤ a l) ∧ (∀ l, a l ≤ a j) ∧
         Real.exp (-Certificate.defect (M*S)) ≤ 4*(a j/a i)/(1+a j/a i)^2 ∧
         4*(a j/a i)/(1+a j/a i)^2 ≤ g/G) := by
  obtain ⟨hd,hl⟩ := arc_rate hb
  obtain ⟨_,hs,hq,he⟩ := solve_shared _ T _ _ hp ht hd
  rw [he w] at hl
  obtain ⟨R,hr,hf⟩ := Certificate.gram _ hs
  refine ⟨hl,⟨R,hr,hf⟩,fun hn => ?_⟩
  have ha := optimize _ M R _ _ w hs hm hr hf hq hn
  have hc := sharp_fraction _ M R _ _ w hs hm hr hf hq hn
  exact ⟨ha.1,ha.2.1,hc.2.2.1,fun R' hr' hf' =>
    (sharp_fraction _ M R' _ _ w hs hm hr' hf' hq hn).2.2.2⟩
end OSG.Flow
