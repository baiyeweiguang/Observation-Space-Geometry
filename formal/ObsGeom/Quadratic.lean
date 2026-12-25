import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic maximization over an open cone. A value attained at an
interior point must be the unconstrained top Rayleigh value. -/
namespace ObsGeom
open Filter
open scoped Topology RealInnerProductSpace

theorem interior_bound {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →ₗ[ℝ] Y) (r : X) (L : ℝ)
    (eq : ‖A r‖^2 = L * ‖r‖^2)
    (localBound : ∀ᶠ x in 𝓝 r, ‖A x‖^2 ≤ L * ‖x‖^2) :
    ∀ v, ‖A v‖^2 ≤ L * ‖v‖^2 := by
  intro v
  have cp : ContinuousAt (fun t : ℝ => r + t • v) 0 := by fun_prop
  have cm : ContinuousAt (fun t : ℝ => r - t • v) 0 := by fun_prop
  have hp : Tendsto (fun t : ℝ => r + t • v) (𝓝 0) (𝓝 r) := by
    simpa using cp.tendsto
  have hm : Tendsto (fun t : ℝ => r - t • v) (𝓝 0) (𝓝 r) := by
    simpa using cm.tendsto
  have hboth := (hp.eventually localBound).and (hm.eventually localBound)
  obtain ⟨eps,he,h⟩ := Metric.eventually_nhds_iff.mp hboth
  obtain ⟨t,ht,hte⟩ := exists_between he
  obtain ⟨u,w⟩ := h (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using hte)
  simp only [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, eq] at u w
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith
end ObsGeom
