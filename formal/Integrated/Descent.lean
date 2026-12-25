import Integrated.Derivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

namespace OSGProof
noncomputable section
open Filter Topology Matrix
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O]

theorem energy_zero {v : O → ℝ} (h : energy v = 0) : v = 0 := by
  have hf := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) (f:=fun i => v i*v i)
    (fun i _ => mul_self_nonneg (v i))).mp h
  funext i
  have ht := hf i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp ht

theorem negative_halves {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0) (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, f ((1/2:ℝ)^n) < f 0 := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),?_⟩
    apply Eventually.of_forall
    intro n
    exact (show (1/2:ℝ)^n ≠ 0 by positivity)
  have hh := ((hasDerivAt_iff_tendsto_slope_zero.mp h).comp ht).eventually_lt_const ha
  filter_upwards [hh] with n hn
  change ((1/2:ℝ)^n)⁻¹ * (f (0+(1/2:ℝ)^n)-f 0) < 0 at hn
  rw [zero_add] at hn
  by_contra! h0
  exact (not_le_of_gt hn) (mul_nonneg (by positivity) (sub_nonneg.mpr h0))

namespace Model
variable (M : Model C P O)

theorem eventually_visible {z : State C P} (hz : M.visible z) (d : State C P) :
    ∀ᶠ n : ℕ in atTop, M.visible (line z d ((1/2:ℝ)^n)) := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold visible
  rw [eventually_all]
  intro i
  have den := (M i).den.deriv z d
  have rho := (M i).rho.deriv z d
  have hd := den.continuousAt.tendsto.eventually_const_lt
    (show 0 < (M i).den.val (line z d 0) by rw [line_zero]; exact (hz i).1)
  have hr := rho.continuousAt.tendsto.eventually_const_lt
    (show 0 < (M i).rho.val (line z d 0) by rw [line_zero]; exact (hz i).2)
  exact ht.eventually (hd.and hr)

variable [DecidableEq C] [DecidableEq P]

def predict := (M.jac 0).gn (M.residual 0)
def correction (z : State C P) := (M.jac 0).solve (-(M.gradient z))

theorem correction_normal (h : (M.jac 0).regular) (z : State C P) :
    (M.jac 0).pull ((M.jac 0).push (M.correction z)) = -M.gradient z :=
  (M.jac 0).normal h _

theorem predictor_slope (h : (M.jac 0).regular) (hv : M.visible 0) :
    HasDerivAt (fun t => M.cost (line 0 M.predict t))
      (-2 * energy ((M.jac 0).push M.predict)) 0 := by
  have he := (M.jac 0).orthogonal h (M.residual 0) M.predict
  rw [add_dotProduct, Design.duality] at he
  change pair (M.gradient 0) M.predict + energy ((M.jac 0).push M.predict) = 0 at he
  rw [show -2 * energy ((M.jac 0).push M.predict) = 2 * pair (M.gradient 0) M.predict by linarith]
  exact M.gradient_correct hv _

def trial (n : ℕ) := line 0 M.predict ((1/2:ℝ)^n)
def improves (base cand : State C P) : Prop :=
  M.visible cand ∧ M.cost cand < M.cost base

theorem eventually_improves (h : (M.jac 0).regular) (hv : M.visible 0) (hn : M.gradient 0 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, M.improves 0 (M.trial n) := by
  have hp : 0 < energy ((M.jac 0).push M.predict) := by
    apply lt_of_le_of_ne (energy_nonneg _)
    intro he
    have hz := energy_zero he.symm
    have H := M.correction_normal h 0
    change (M.jac 0).pull ((M.jac 0).push M.predict) = -M.gradient 0 at H
    rw [hz] at H
    have hh : (M.jac 0).pull 0 = 0 := by simp [Design.pull]
    rw [hh,eq_comm,neg_eq_zero] at H
    exact hn H
  have hd := negative_halves (M.predictor_slope h hv) (by linarith)
  simp only [line_zero] at hd
  exact (M.eventually_visible hv M.predict).and hd

end Model
end
end OSGProof
