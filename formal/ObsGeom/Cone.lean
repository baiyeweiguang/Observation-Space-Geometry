import ObsGeom.Parallel
import ObsGeom.Quadratic
import ObsGeom.Variation
import ObsGeom.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Global spectral criterion for the centered parallel camera model.
The top eigenvalue is characterized by a quadratic upper bound on all vectors.
This includes multiple top eigenvalues and zero matrices. -/
noncomputable section
namespace ObsGeom
open Filter
open scoped Topology RealInnerProductSpace
variable {I X Y : Type*} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def tracksMap (A : I → Y) : EuclideanSpace ℝ I →ₗ[ℝ] Y where
  toFun x := aggregate A x.ofLp
  map_add' x y := by simp [aggregate, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [aggregate, Finset.smul_sum, smul_smul]

theorem euclidean_square (x : EuclideanSpace ℝ I) :
    ‖x‖^2 = ∑ i, (x i)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Normalization transfers the positive-sphere bound to an open neighborhood. -/
theorem cone_bound (T : EuclideanSpace ℝ I →ₗ[ℝ] Y) (r : EuclideanSpace ℝ I)
    (hr : positiveUnit r.ofLp)
    (h : ∀ q : EuclideanSpace ℝ I, positiveUnit q.ofLp → ‖T q‖^2 ≤ ‖T r‖^2) :
    ∀ v, ‖T v‖^2 ≤ ‖T r‖^2 * ‖v‖^2 := by
  apply interior_bound T r
  · rw [euclidean_square, hr.2, mul_one]
  have hp : ∀ᶠ x in 𝓝 r, ∀ i, 0 < x i := by
    apply eventually_all.mpr
    intro i
    exact (EuclideanSpace.proj i (𝕜 := ℝ)).continuous.continuousAt.eventually
      (eventually_gt_nhds (hr.1 i))
  filter_upwards [hp] with x hx
  by_cases he : x = 0
  · simp [he]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr he
  let q := ‖x‖⁻¹ • x
  have hq : positiveUnit q.ofLp := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [q, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hpos) (hx i)
    · rw [← euclidean_square, show ‖q‖ = 1 by
        rw [show q = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'], one_pow]
  have hu := h q hq
  have eq : ‖x‖ • q = x := smul_inv_smul₀ hpos.ne' x
  calc
    ‖T x‖^2 = ‖T (‖x‖ • q)‖^2 := by rw [eq]
    _ = ‖T q‖^2 * ‖x‖^2 := by rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos, mul_pow, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (sq_nonneg _)

variable [FiniteDimensional ℝ Y]

theorem bound_eigen [FiniteDimensional ℝ X] (T : X →ₗ[ℝ] Y) (r : X) (L : ℝ)
    (eq : ‖T r‖^2 = L * ‖r‖^2) (bound : ∀ v, ‖T v‖^2 ≤ L * ‖v‖^2) :
    LinearMap.adjoint T (T r) = L • r := by
  apply ext_inner_right ℝ
  intro v
  have hm : IsLocalMax (fun t : ℝ => ‖T r + t • T v‖^2 - L * ‖r + t • v‖^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have e := bound (r + t • v)
    rw [map_add, map_smul] at e
    simpa only [zero_smul, add_zero, eq, sub_self] using
      (show ‖T r + t • T v‖^2 - L * ‖r + t • v‖^2 ≤ ‖T r‖^2 - L * ‖r‖^2 by linarith)
  have ht := hasDerivAt_id' (0 : ℝ)
  have h₁ := ((ht.smul_const (T v)).const_add (T r)).norm_sq
  have h₂ := ((ht.smul_const v).const_add r).norm_sq.const_mul L
  have ha := hm.hasDerivAt_eq_zero (h₁.sub h₂)
  simp only [zero_smul, add_zero, one_smul] at ha
  rw [LinearMap.adjoint_inner_left, real_inner_smul_left]
  linarith

def topDirection (T : EuclideanSpace ℝ I →ₗ[ℝ] Y) (r : EuclideanSpace ℝ I) : Prop :=
  ∃ L : ℝ, LinearMap.adjoint T (T r) = L • r ∧ ∀ v, ‖T v‖^2 ≤ L * ‖v‖^2

theorem track_optimal_spectral (A : I → Y) (r : EuclideanSpace ℝ I) (b : Y)
    (hr : positiveUnit r.ofLp) :
    (∀ q, positiveUnit q → ∀ c, trackError A r.ofLp b ≤ trackError A q c) ↔
    (b = tracksMap A r ∧ topDirection (tracksMap A) r) := by
  rw [track_optimal A r.ofLp b hr]
  refine and_congr_right fun _ => ?_
  let T := tracksMap A
  constructor
  · intro hm
    have hall := cone_bound T r hr (fun q hq => hm q.ofLp hq)
    exact ⟨‖T r‖^2, bound_eigen T r _ (by rw [euclidean_square, hr.2, mul_one]) hall, hall⟩
  · rintro ⟨L,he,hall⟩ q hq
    have e := congrArg (fun x => ⟪x,r⟫) he
    simp only [LinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at e
    rw [euclidean_square r, hr.2, mul_one] at e
    have h := hall (WithLp.toLp 2 q)
    rw [euclidean_square, show (∑ i, ((WithLp.toLp 2 q : EuclideanSpace ℝ I) i)^2) = 1
      from hq.2, mul_one, ← e] at h
    exact h

theorem track_exists_spectral (A : I → Y) :
    (∃ r b, positiveUnit r ∧
      ∀ q, positiveUnit q → ∀ c, trackError A r b ≤ trackError A q c) ↔
    (∃ r : EuclideanSpace ℝ I, positiveUnit r.ofLp ∧ topDirection (tracksMap A) r) := by
  constructor
  · rintro ⟨r,b,hr,h⟩
    exact ⟨WithLp.toLp 2 r, hr, ((track_optimal_spectral A (WithLp.toLp 2 r) b hr).mp h).2⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r.ofLp, tracksMap A r, hr,
      (track_optimal_spectral A r (tracksMap A r) hr).mpr ⟨rfl,h⟩⟩
end ObsGeom
