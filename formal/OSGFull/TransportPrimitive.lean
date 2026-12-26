import OSGFull.TransportWeight
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory Filter Set Metric Function
open scoped NNReal Interval Topology
namespace OSG.Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b c : ℝ}

abbrev Segment (a b : ℝ) := ↥(Icc (min a b) (max a b))
def clamp (a b : ℝ) : ℝ → Segment a b :=
  projIcc (min a b) (max a b) min_le_max

def velocity (A : C(Segment a b,E →L[ℝ] E)) (c : ℝ) (u : C(Segment a b,E)) (r : ℝ) :=
  weight a b c r • A (clamp a b r) (u (clamp a b r))

def primitive (A : C(Segment a b,E →L[ℝ] E)) (x : E) (c : ℝ)
    (u : C(Segment a b,E)) (t : ℝ) : E :=
  x + ∫ r in a..t, velocity A c u r

variable (A : C(Segment a b,E →L[ℝ] E)) (x : E) (c : ℝ)

omit [CompleteSpace E] in
theorem vel_cont (u : C(Segment a b,E)) : Continuous (velocity A c u) := by
  have hp : Continuous (clamp a b) := continuous_projIcc
  exact (weight_cont a b c).smul ((A.continuous.comp hp).clm_apply (u.continuous.comp hp))

theorem primitive_deriv (u : C(Segment a b,E)) (t : ℝ) :
    HasDerivAt (primitive A x c u) (velocity A c u t) t := by
  have hf := vel_cont A c u
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add x

def iteration (u : C(Segment a b,E)) : C(Segment a b,E) :=
  ⟨fun t => (weight a b c t)⁻¹ • primitive A x c u t,by
    have h : Continuous (primitive A x c u) :=
      continuous_iff_continuousAt.mpr fun r => (primitive_deriv A x c u r).continuousAt
    exact (((weight_cont a b c).inv₀ (fun r => (weight_pos _ _ _ r).ne')).smul h).comp
      continuous_subtype_val⟩

omit [CompleteSpace E] in
theorem vel_lip (hc : ∀ t, ‖A t‖ ≤ c) (u v : C(Segment a b,E)) (r : ℝ) :
    ‖velocity A c u r - velocity A c v r‖ ≤ weight a b c r * (c * dist u v) := by
  let t := clamp a b r
  have hh := weight_pos a b c r
  unfold velocity
  rw [← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply ((A t).le_opNorm (u t - v t)).trans
  rw [← dist_eq_norm]
  exact mul_le_mul (hc t) (ContinuousMap.dist_apply_le_dist t) dist_nonneg
    ((norm_nonneg _).trans (hc t))

end OSG.Transport
