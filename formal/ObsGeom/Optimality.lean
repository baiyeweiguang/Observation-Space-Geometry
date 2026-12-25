import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonlinear global optimality in a whitened observation space. No regularity
or convexity of M is assumed. Infima over empty sets are handled separately. -/
noncomputable section
namespace ObsGeom
open scoped RealInnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def Best (M : Set Y) (y p : Y) : Prop :=
  p ∈ M ∧ ∀ q ∈ M, ‖y - p‖^2 ≤ ‖y - q‖^2

def UniqueBest (M : Set Y) (y p : Y) : Prop :=
  p ∈ M ∧ ∀ q ∈ M, q ≠ p → ‖y - p‖^2 < ‖y - q‖^2

theorem best_exists [FiniteDimensional ℝ Y] (M : Set Y) (y : Y)
    (closed : IsClosed M) (hne : M.Nonempty) : ∃ p, Best M y p := by
  obtain ⟨p,hp,he⟩ := closed.exists_infDist_eq_dist hne y
  refine ⟨p,hp,fun q hq => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← he]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hq) _

theorem chord_identity (p q y : Y) :
    ‖y-q‖^2 - ‖y-p‖^2 = ‖q-p‖^2 - 2*⟪y-p,q-p⟫ := by
  rw [show y-q = (y-p) - (q-p) by abel, norm_sub_sq_real]
  ring

theorem best_iff_chords (M : Set Y) (p y : Y) :
    Best M y p ↔ p ∈ M ∧ ∀ q ∈ M, 2*⟪y-p,q-p⟫ ≤ ‖q-p‖^2 := by
  unfold Best
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun _ => ?_
  rw [← sub_nonneg, chord_identity, sub_nonneg]

theorem unique_iff_chords (M : Set Y) (p y : Y) :
    UniqueBest M y p ↔ p ∈ M ∧ ∀ q ∈ M, q ≠ p → 2*⟪y-p,q-p⟫ < ‖q-p‖^2 := by
  unfold UniqueBest
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [← sub_pos, chord_identity, sub_pos]

def thresholds (M : Set Y) (p n : Y) : Set ℝ :=
  {s | ∃ q ∈ M, 0 < ⟪n,q-p⟫ ∧ s = ‖q-p‖^2 / (2*⟪n,q-p⟫)}

theorem thresholds_bdd (M : Set Y) (p n : Y) : BddBelow (thresholds M p n) := by
  refine ⟨0, ?_⟩
  rintro s ⟨q,_,h,rfl⟩
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem ray_best (M : Set Y) {p : Y} (hp : p ∈ M) (n : Y) {t : ℝ} (ht : 0 ≤ t) :
    Best M (p+t • n) p ↔ ∀ s ∈ thresholds M p n, t ≤ s := by
  rw [best_iff_chords]
  constructor
  · rintro ⟨_,h⟩ _ ⟨q,hq,hn,rfl⟩
    have H := h q hq
    rw [add_sub_cancel_left, real_inner_smul_left] at H
    rw [le_div_iff₀ (by linarith : 0 < 2*⟪n,q-p⟫)]
    linarith
  · intro h
    refine ⟨hp, fun q hq => ?_⟩
    rw [add_sub_cancel_left, real_inner_smul_left]
    by_cases hn : 0 < ⟪n,q-p⟫
    · have H := h _ ⟨q,hq,hn,rfl⟩
      rw [le_div_iff₀ (by linarith : 0 < 2*⟪n,q-p⟫)] at H
      linarith
    · have H := mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hn)
      linarith [sq_nonneg ‖q-p‖]

theorem ray_radius (M : Set Y) {p : Y} (hp : p ∈ M) (n : Y)
    (ne : (thresholds M p n).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    Best M (p+t • n) p ↔ t ≤ sInf (thresholds M p n) := by
  rw [ray_best M hp n ht]
  exact ⟨le_csInf ne,fun h _ hs => h.trans (csInf_le (thresholds_bdd M p n) hs)⟩

theorem ray_unique (M : Set Y) {p : Y} (hp : p ∈ M) (n : Y)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ thresholds M p n, t < s) :
    UniqueBest M (p+t • n) p := by
  rw [unique_iff_chords]
  refine ⟨hp, fun q hq hne => ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_left]
  by_cases hn : 0 < ⟪n,q-p⟫
  · have H := h _ ⟨q,hq,hn,rfl⟩
    rw [lt_div_iff₀ (by linarith : 0 < 2*⟪n,q-p⟫)] at H
    linarith
  · have H := mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hn)
    have hnz : ‖q-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    linarith [sq_pos_of_ne_zero hnz]

theorem below_radius_unique (M : Set Y) {p : Y} (hp : p ∈ M) (n : Y)
    {t : ℝ} (ht : 0 ≤ t) (h : t < sInf (thresholds M p n)) :
    UniqueBest M (p+t • n) p :=
  ray_unique M hp n ht (fun _ hs => h.trans_le (csInf_le (thresholds_bdd M p n) hs))

theorem no_forward_unique (M : Set Y) {p : Y} (hp : p ∈ M) (n : Y)
    {t : ℝ} (ht : 0 ≤ t) (h : thresholds M p n = ∅) :
    UniqueBest M (p+t • n) p :=
  ray_unique M hp n ht (fun s hs => by rw [h] at hs; exact False.elim hs)

/-- A strict quadratic margin controls the displacement of any competing
observation after the data are perturbed, without a convexity assumption. -/
theorem margin_stability {p q y z : Y} {a : ℝ}
    (ha : a * ‖q-p‖^2 ≤ ‖y-q‖^2 - ‖y-p‖^2)
    (hq : ‖z-q‖^2 ≤ ‖z-p‖^2) :
    a * ‖q-p‖ ≤ 2 * ‖z-y‖ := by
  by_cases he : q = p
  · rw [he, sub_self, norm_zero, mul_zero]
    linarith [norm_nonneg (z-y)]
  have hp : 0 < ‖q-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hz := chord_identity p q z
  rw [chord_identity] at ha
  rw [show z-p = (z-y)+(y-p) by abel] at hz hq
  rw [inner_add_left] at hz
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith [real_inner_le_norm (z-y) (q-p)]

/-- For a proposed point, a strict chord bound provides a quantitative margin. -/
theorem chord_margin {p q y : Y} {a : ℝ}
    (h : 2*⟪y-p,q-p⟫ ≤ (1-a) * ‖q-p‖^2) :
    a * ‖q-p‖^2 ≤ ‖y-q‖^2 - ‖y-p‖^2 := by
  rw [chord_identity]
  linarith

/-- Sufficient polynomial certificate on an arbitrary lift X. The term 'penalty'
vanishes on the feasible set and may contain unrestricted equality multipliers. -/
theorem lift_certificate {X : Type*} (S : Set X) (obs : X → Y) (y p : Y)
    (hp : p ∈ obs '' S) (penalty : X → ℝ) (vanish : ∀ x ∈ S, penalty x = 0)
    (a : ℝ) (ha : 0 < a)
    (cert : ∀ x, 0 ≤ (1-a)*‖obs x-p‖^2 - 2*⟪y-p,obs x-p⟫ + penalty x) :
    UniqueBest (obs '' S) y p := by
  rw [unique_iff_chords]
  refine ⟨hp, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hne
  have hc := cert x
  rw [vanish x hx] at hc
  have hh := mul_pos ha (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

/-- If all local lower bounds add to the proposed global cost, it is optimal.
The separator messages may have either sign. -/
theorem additive_certificate {I X : Type*} [Fintype I] (S : Set X) (p : X)
    (hp : p ∈ S) (cost : X → ℝ) (localCost msg : I → X → ℝ)
    (split : ∀ x ∈ S, cost x = ∑ i, localCost i x)
    (balanced : ∀ x ∈ S, ∑ i, msg i x = 0)
    (localMin : ∀ i x, x ∈ S → localCost i p + msg i p ≤ localCost i x + msg i x) :
    ∀ x ∈ S, cost p ≤ cost x := by
  intro x hx
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localMin i x hx)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, balanced p hp, balanced x hx,
      add_zero, add_zero, ← split p hp, ← split x hx] at h
  exact h
end ObsGeom
