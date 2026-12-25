import Integrated.World
import Integrated.Convergence
import Mathlib.Analysis.Calculus.MeanValue

namespace OSGProof.Model
open Filter Topology
noncomputable section
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O] [DecidableEq C] [DecidableEq P]
variable (M : Model C P O)

/-- The unguarded pullback step, with a fixed base chart and fixed Schur matrix. -/
def chord (x : State C P) := x + M.correction x

theorem first_predict : M.chord 0 = M.predict := by
  unfold chord
  rw [zero_add]
  rfl

theorem stationary_fixed (s : State C P) (hs : M.gradient s = 0) : M.chord s = s := by
  simp [chord,correction,Design.solve,hs]

/-- An operator-norm differential estimate on the ball suffices. In Lean this
uses the product sup norm on the actual coefficient arrays. -/
theorem chord_order (s : State C P) (hs : M.gradient s = 0)
    (A : State C P → State C P →L[ℝ] State C P)
    (a : ℝ) (ha : 0 ≤ a) (hb : a*‖s‖ < 1)
    (hd : ∀ y ∈ Metric.closedBall s ‖s‖, HasFDerivWithinAt M.chord (A y) (Metric.closedBall s ‖s‖) y)
    (hu : ∀ y ∈ Metric.closedBall s ‖s‖, ‖A y‖ ≤ a*‖s‖) :
    ‖M.chord M.predict-s‖ ≤ a^2*‖s‖^3 ∧
    ‖M.chord (M.chord M.predict)-s‖ ≤ a^3*‖s‖^4 ∧
    Tendsto (fun n : ℕ => M.chord^[n] 0) atTop (𝓝 s) := by
  have hz : ‖(0 : State C P)-s‖ = ‖s‖ := by rw [zero_sub,norm_neg]
  have he : ∀ y, ‖y-s‖ ≤ ‖(0:State C P)-s‖ →
      ‖M.chord y-M.chord s‖ ≤ a*‖(0:State C P)-s‖*‖y-s‖ := by
    rw [hz]
    intro y hy
    have hy' : y ∈ Metric.closedBall s ‖s‖ := by rw [Metric.mem_closedBall,dist_eq_norm];exact hy
    exact (convex_closedBall s ‖s‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hu
      (Metric.mem_closedBall_self (norm_nonneg s)) hy'
  have hp := M.stationary_fixed s hs
  have hk : a * ‖(0:State C P)-s‖ < 1 := by rwa [hz]
  have hc := Curvature.cubicBound _ _ _ a ha hp he hk.le
  have hq := Curvature.quarticBound _ _ _ a ha hp he hk.le
  rw [M.first_predict,hz] at hc hq
  exact ⟨hc,hq,Curvature.chordLimit _ _ _ _ (mul_nonneg ha (norm_nonneg _)) hp he hk⟩
end
end OSGProof.Model
