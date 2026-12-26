import OSGFull.TransportLinear
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory Filter Set Metric Function
open scoped NNReal Interval Topology
namespace OSG.Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b c : ℝ}

open Matrix OSG.Flow
open scoped ContDiff
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    {f : X n → X m} {x : ℝ → X n}

def action (n : Type) [Fintype n] [DecidableEq n] :
    Matrix n n ℝ ≃L[ℝ] (X n →L[ℝ] X n) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem generator_cont {r : ℝ}
    (hf : ContDiffAt ℝ 2 f (x r)) (hx : ContDiffAt ℝ 1 x r)
    (hi : Function.Injective (J f (x r)).mulVec) :
    ContinuousAt (fun u => -action n (gamma f (x u) (deriv x u))) r := by
  classical
  have hj : ContinuousAt (fun s => J f (x s)) r :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i =>
      (smoothJ₂ (a := (r,x r)) hf j i).continuousAt.comp (f := x) hx.continuousAt
  have hk : ContinuousAt (fun s => K f (x s)) r := by
    refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i =>
      continuousAt_pi.mpr fun l => ?_
    have h := ((smoothJ₂ (a := (r,x r)) hf j i).fderiv_right
      (m := 0) (by norm_num)).continuousAt
    exact (h.clm_apply (continuousAt_const (y := (Pi.single l (1:ℝ) : X n)))).comp (f := x) hx.continuousAt
  have hp : ((J f (x r))ᵀ * J f (x r)).PosDef := by
    simpa using (Matrix.PosDef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same hi
  have hinv : ContinuousAt (fun s => ((J f (x s))ᵀ * J f (x s))⁻¹) r := by
    have hc : Continuous (fun U : Matrix m n ℝ => Uᵀ * U) :=
      continuous_id.matrix_transpose.matrix_mul continuous_id
    exact (inv_cont _ hp.isUnit).comp (f := fun s => (J f (x s))ᵀ * J f (x s))
      (hc.continuousAt.comp hj)
  have hd : ContinuousAt (deriv x) r :=
    ((hx.fderiv_right (m := 0) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  have hD : ContinuousAt (fun u => DJ f (x u) (deriv x u)) r := by
    refine continuousAt_pi.mpr fun j => ?_
    have hh : ContinuousAt (fun u => K f (x u) j) r := continuousAt_pi.mp hk j
    have hl : Continuous (fun p : Matrix n n ℝ × X n => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hl.continuousAt.comp (f := fun s => (K f (x s) j,deriv x s)) (hh.prodMk_nhds hd)
  have hl : Continuous (fun p : Matrix n n ℝ × Matrix m n ℝ × Matrix m n ℝ =>
      p.1 * p.2.1ᵀ * p.2.2) :=
    (continuous_fst.matrix_mul continuous_snd.fst.matrix_transpose).matrix_mul continuous_snd.snd
  have hv := hl.continuousAt.comp (x := r) (f := fun u =>
    (((J f (x u))ᵀ * J f (x u))⁻¹,J f (x u),DJ f (x u) (deriv x u)))
    (hinv.prodMk_nhds (hj.prodMk_nhds hD))
  exact ((action n).continuous.continuousAt.comp (f := fun u => gamma f (x u) (deriv x u)) hv).neg

theorem frame {t : ℝ} (hf : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 2 f (x r))
    (hx : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 1 x r)
    (hi : ∀ r ∈ uIcc 0 t, Function.Injective (J f (x r)).mulVec) :
    ∃ P : ℝ → Matrix n n ℝ, parallelTo f x P t := by
  let A := fun r => -action n (gamma f (x r) (deriv x r))
  have hc : ContinuousOn A (uIcc t 0) := by
    rw [uIcc_comm]
    exact fun r hr => (generator_cont (hf r hr) (hx r hr) (hi r hr)).continuousWithinAt
  choose u hu hd using fun i : n => linear_ode A hc ((1 : Matrix n n ℝ) i)
  refine ⟨fun r => Matrix.of (fun i => u i r),Matrix.ext fun i j => congrFun (hu i) j,?_⟩
  intro r hr i
  rw [uIcc_comm] at hr
  exact hd i r hr

theorem defect (v y : X m) (k t : ℝ) (ε : ℝ → X n)
    (hf : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 2 f (x r))
    (hx : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ 1 x r)
    (hi : ∀ r ∈ uIcc 0 t, Function.Injective (J f (x r)).mulVec)
    (he : ∀ r ∈ uIcc 0 t, covH f y v r (x r) *ᵥ deriv x r =
      Flow.b f v (x r) - k • G f y v (r,x r) + ε r) :
    ∃ P : ℝ → Matrix n n ℝ, parallelTo f x P t ∧ ∀ i : n,
      G f y v (t,x t) i = Real.exp (-k*t) * (P 0 *ᵥ G f y v (0,x 0)) i +
        ∫ r in (0:ℝ)..t, Real.exp (-k*(t-r)) * (P r *ᵥ ε r) i := by
  obtain ⟨P,hP⟩ := frame hf hx hi
  exact ⟨P,hP,covariant_defect v y k t ε hf hx hi hP he⟩

end OSG.Transport
