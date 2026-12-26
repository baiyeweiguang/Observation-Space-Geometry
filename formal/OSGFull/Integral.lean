import OSGFull.Work
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Matrix Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace OSG.Flow
variable {n k m : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m]

theorem integral_of_work (L W V R U : ℝ → ℝ)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt L (-(W t)) t)
    (hw : ContinuousOn W (Icc (0:ℝ) 1))
    (hr : ContinuousOn R (Icc (0:ℝ) 1))
    (hu : ContinuousOn U (Icc (0:ℝ) 1))
    (he : ∀ t ∈ Icc (0:ℝ) 1, W t - R t = V t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ R t ∧ R t ≤ U t) :
    0 ≤ L 0 - L 1 - (∫ t in (0:ℝ)..1, V t) ∧
    L 0 - L 1 - (∫ t in (0:ℝ)..1, V t) ≤ (∫ t in (0:ℝ)..1, U t) := by
  have hw' := hw.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hr' := hr.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hu' := hu.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => -L s) (W t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa using (hl t ht).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hw'
  have hh : (∫ t in (0:ℝ)..1, V t) = (∫ t in (0:ℝ)..1, W t) - ∫ t in (0:ℝ)..1, R t := by
    rw [← intervalIntegral.integral_sub hw' hr']
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (he t ht).symm
  have hn : 0 ≤ ∫ t in (0:ℝ)..1, R t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t ht => (hb t ht).1)
  have hm := intervalIntegral.integral_mono_on zero_le_one hr' hu' (fun t ht => (hb t ht).2)
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem integrated_shortfall [Nonempty n]
    {f : X (n ⊕ k) → X m} {y v : X m} {x : ℝ → X (n ⊕ k)}
    {T M : ℝ → Matrix n n ℝ} {w : ℝ → X n}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, stationaryArc f y v x t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, (A f y v (t,x t)).PosDef)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (T t))
    (hm : ∀ t ∈ Icc (0:ℝ) 1, (M t).PosDef)
    (hc : ContinuousOn T (Icc (0:ℝ) 1))
    (hM : ContinuousOn M (Icc (0:ℝ) 1)) (hw : ContinuousOn w (Icc (0:ℝ) 1)) :
    let W := fun t => A f y v (t,x t)
    let b₀ := fun t => b f v (x t)
    let S := fun t => schur (W t) (T t)
    let h := fun t => load (W t) (T t) (b₀ t)
    let q := fun t => shared (deriv x t) (T t)
    let w' := fun t => improve (S t) (M t) (h t) (w t)
    let V := fun t => baseline (W t) (b₀ t) + Query.score (S t) (h t) (w' t)
    let L := Path.finalLoss (f ∘ x) y v
    let diff := L 0 - L 1 - ∫ t in (0:ℝ)..1, (1-t) * V t
    (∀ t ∈ Icc (0:ℝ) 1, h t - S t *ᵥ w t = 0 → w' t = w t) ∧
    0 ≤ diff ∧ diff ≤ ∫ t in (0:ℝ)..1,
      (1-t)*(1-Real.exp (-Certificate.defect (M t * S t))) * gap (S t) (q t) (w t) := by
  intro W b₀ S h q w' V L diff
  let I := Icc (0:ℝ) 1
  have he (t : ℝ) (h₁ : t ∈ I) :=
    solve_shared (W t) (T t) (b₀ t) (deriv x t) (hp t h₁) (ht t h₁) (arc_rate (hb t h₁)).1
  have hs (t : ℝ) (h₁ : t ∈ I) : (S t).PosDef := (he t h₁).2.1
  have hq (t : ℝ) (h₁ : t ∈ I) : S t *ᵥ q t = h t := (he t h₁).2.2.1
  have hr (t : ℝ) (h₁ : t ∈ I) := residual_bounds _ _ _ _ (w t) (hs t h₁) (hm t h₁) (hq t h₁)
  have cs : ContinuousOn S I := fun t h₁ => schur_cont (W := W) (T := T)
    (A_cont _ _ (hb t h₁)).continuousWithinAt (hc t h₁) (hp t h₁)
  have cq : ContinuousOn q I := fun t h₁ =>
    shared_cont (x := x) (hb t h₁).2.1 (hc t h₁) (ht t h₁)
  let R := fun t => (1-t)*gap (S t) (q t) (w' t)
  let Z := fun t => (1-t)*(deriv x t ⬝ᵥ W t *ᵥ deriv x t)
  have c1 : ContinuousOn (fun t : ℝ => 1-t) I := continuousOn_const.sub continuousOn_id
  have cr : ContinuousOn R I := by
    apply c1.mul
    apply (corrected_cont cs hM cq hw hs hm).congr
    intro t h₁
    unfold w'
    dsimp only
    rw [hq t h₁]
  refine ⟨fun t h₁ => (hr t h₁).2.2.2,?_⟩
  apply integral_of_work L Z (fun t => (1-t)*V t) R _
    (fun t h₁ => (arc_rate (hb t h₁)).2)
    (fun t h₁ => (work_cont (hb t h₁)).continuousWithinAt) cr
  · exact fun t h₁ => ((c1 t h₁).mul (discounted_cont (cs t h₁) (hM t h₁)
      (hs t h₁) (hm t h₁))).mul (gap_cont (cs t h₁) (cq t h₁) (hw t h₁))
  · intro t h₁
    have hu : deriv x t ⬝ᵥ W t *ᵥ deriv x t = V t + gap (S t) (q t) (w' t) :=
      (he t h₁).2.2.2 (w' t)
    unfold Z R
    rw [hu,mul_add,add_sub_cancel_right]
  · intro t h₁
    have ho := sub_nonneg.mpr h₁.2
    exact ⟨mul_nonneg ho (hr t h₁).1, (mul_le_mul_of_nonneg_left (hr t h₁).2.1 ho).trans_eq
      (mul_assoc _ _ _).symm⟩
end OSG.Flow
