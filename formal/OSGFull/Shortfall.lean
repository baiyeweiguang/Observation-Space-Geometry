import OSGFull.Velocity
import Mathlib.Topology.Instances.Matrix
open Matrix Filter Set
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

theorem residual_bounds [Nonempty n] (S M : Matrix n n ℝ) (h q w : X n)
    (hs : S.PosDef) (hm : M.PosDef) (hq : S *ᵥ q = h) :
    let u := improve S M h w
    0 ≤ gap S q u ∧
      gap S q u ≤ (1 - Real.exp (-Certificate.defect (M*S))) * gap S q w ∧
      gap S q u ≤ gap S q w ∧
      (h - S *ᵥ w = 0 → u = w) := by
  have nn (x : X n) : 0 ≤ gap S q x := by
    simpa [gap] using hs.posSemidef.dotProduct_mulVec_nonneg (q-x)
  by_cases he : h - S *ᵥ w = 0
  · have eq : improve S M h w = w := by simp [improve,he]
    have hw : q = w := mulVec_injective_of_isUnit hs.isUnit (hq.trans (sub_eq_zero.mp he))
    simp [eq,hw,gap]
  obtain ⟨R,hR,hf⟩ := Certificate.gram S hs
  have hu := optimize S M R h q w hs hm hR hf hq he
  have hl := (le_div_iff₀ hu.2.1).mp hu.2.2
  have hsym : Sᵀ = S := by simpa using hs.isHermitian.eq
  have heq (x : X n) : h ⬝ᵥ q = Query.score S h x + gap S q x :=
    Query.shortfall S h x q hsym hq
  have hgain : Real.exp (-Certificate.defect (M*S)) * gap S q w ≤
      Query.score S h (improve S M h w) - Query.score S h w := hl
  refine ⟨nn _,?_,?_,fun e => False.elim (he e)⟩
  · linarith only [heq w,heq (improve S M h w),hgain]
  · linarith only [heq w,heq (improve S M h w),hgain,
      mul_nonneg (Real.exp_pos (-Certificate.defect (M*S))).le (nn w)]

omit [DecidableEq n] [Fintype k] [DecidableEq k] in
theorem mv_cont {H : Set ℝ} {t : ℝ} {F : ℝ → Matrix k n ℝ} {w : ℝ → X n}
    (hF : ContinuousWithinAt F H t) (hw : ContinuousWithinAt w H t) :
    ContinuousWithinAt (fun r => F r *ᵥ w r) H t := by
  have h : Continuous (fun p : Matrix k n ℝ × X n => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.continuousAt.comp_continuousWithinAt (hF.prodMk hw)

omit [DecidableEq n] in
theorem dot_cont {H : Set ℝ} {t : ℝ} {v w : ℝ → X n}
    (hv : ContinuousWithinAt v H t) (hw : ContinuousWithinAt w H t) :
    ContinuousWithinAt (fun r => v r ⬝ᵥ w r) H t := by
  have h : Continuous (fun p : X n × X n => p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  exact h.continuousAt.comp_continuousWithinAt (hv.prodMk hw)

omit [DecidableEq n] in
theorem gap_cont {H : Set ℝ} {t : ℝ} {S : ℝ → Matrix n n ℝ} {q w : ℝ → X n}
    (hs : ContinuousWithinAt S H t) (hq : ContinuousWithinAt q H t)
    (hw : ContinuousWithinAt w H t) :
    ContinuousWithinAt (fun r => gap (S r) (q r) (w r)) H t :=
  dot_cont (hq.sub hw) (mv_cont hs (hq.sub hw))

theorem discounted_cont {H : Set ℝ} {t : ℝ} {S M : ℝ → Matrix n n ℝ}
    (hs : ContinuousWithinAt S H t) (hm : ContinuousWithinAt M H t)
    (hp : (S t).PosDef) (hr : (M t).PosDef) :
    ContinuousWithinAt (fun r => 1 - Real.exp (-Certificate.defect (M r*S r))) H t := by
  have hf := hm.mul hs
  have ht : Continuous (fun p : Matrix n n ℝ => p.trace) := continuous_id.matrix_trace
  have hd : Continuous (fun p : Matrix n n ℝ => p.det) := continuous_id.matrix_det
  have hn : (M t*S t).det ≠ 0 := by rw [det_mul];exact (mul_pos hr.det_pos hp.det_pos).ne'
  have h := ((ht.continuousAt.comp_continuousWithinAt hf).sub (continuousWithinAt_const (b := (Fintype.card n:ℝ)))).sub
    ((hd.continuousAt.comp_continuousWithinAt hf).log hn)
  exact continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt
    h.neg)

theorem corrected_cont [Nonempty n] {H : Set ℝ} {S M : ℝ → Matrix n n ℝ} {q w : ℝ → X n}
    (hs : ContinuousOn S H) (hm : ContinuousOn M H)
    (hq : ContinuousOn q H) (hw : ContinuousOn w H)
    (hp : ∀ t ∈ H, (S t).PosDef) (hr : ∀ t ∈ H, (M t).PosDef) :
    ContinuousOn (fun t => gap (S t) (q t) (improve (S t) (M t) (S t *ᵥ q t) (w t))) H := by
  intro t ht
  let e := fun t => S t *ᵥ q t - S t *ᵥ w t
  let p := fun t => M t *ᵥ e t
  have he : ContinuousWithinAt e H t :=
    (mv_cont (hs t ht) (hq t ht)).sub (mv_cont (hs t ht) (hw t ht))
  have hc : ContinuousWithinAt p H t := mv_cont (hm t ht) he
  by_cases hz : e t = 0
  · have h0 : q t = w t := mulVec_injective_of_isUnit (hp t ht).isUnit (sub_eq_zero.mp hz)
    have hz' : gap (S t) (q t) (w t) = 0 := by simp [gap,h0]
    have ha := gap_cont (hs t ht) (hq t ht) (hw t ht)
    rw [ContinuousWithinAt,hz'] at ha
    have hx := residual_bounds _ _ _ _ (w t) (hp t ht) (hr t ht) (show S t *ᵥ q t = _ from rfl)
    simp only [ContinuousWithinAt,hx.2.2.2 hz,hz']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    · filter_upwards [self_mem_nhdsWithin] with r hr'
      exact (residual_bounds _ _ _ _ (w r) (hp r hr') (hr r hr') rfl).1
    · filter_upwards [self_mem_nhdsWithin] with r hr'
      exact (residual_bounds _ _ _ _ (w r) (hp r hr') (hr r hr') rfl).2.2.1
  have hn : p t ≠ 0 := fun eq => hz (mulVec_injective_of_isUnit (hr t ht).isUnit
    (eq.trans (mulVec_zero _).symm))
  have hden : p t ⬝ᵥ S t *ᵥ p t ≠ 0 := by
    simpa using ((hp t ht).dotProduct_mulVec_pos hn).ne'
  have hb := (dot_cont hc he).div (dot_cont hc (mv_cont (hs t ht) hc)) hden
  exact gap_cont (hs t ht) (hq t ht) ((hw t ht).add (hb.smul hc))
end OSG.Flow
