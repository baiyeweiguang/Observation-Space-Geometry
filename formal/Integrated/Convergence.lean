import Integrated.Decode
import Mathlib.Data.Real.Sqrt
/-! Carry the finite-step margin through the accepted stereo run. -/
namespace OSGProof
noncomputable section
open Filter Topology
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O]
def magnitude (r : O → ℝ) := Real.sqrt (energy r)
theorem mag_sq (r : O → ℝ) : magnitude r ^ 2 = energy r :=
  Real.sq_sqrt (energy_nonneg _)
theorem mag_add (x y : O → ℝ) : magnitude (x+y) ≤ magnitude x + magnitude y := by
  have h : x ⬝ᵥ y ≤ magnitude x*magnitude y := by
    simpa only [dotProduct,magnitude,energy,pow_two] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hx : 0 ≤ magnitude x := Real.sqrt_nonneg _
  have hy : 0 ≤ magnitude y := Real.sqrt_nonneg _
  have H : magnitude (x+y)^2 ≤ (magnitude x + magnitude y)^2 := by
    rw [mag_sq,square_expand,add_sq,mag_sq,mag_sq]
    linarith
  nlinarith

namespace Model
variable [DecidableEq C] [DecidableEq P] (M : Model C P O)
def motion := (M.jac 0).push M.predict
def approx := M.residual 0 + M.motion
def defect := M.residual M.predict - M.approx

theorem predicted_gain (hr : (M.jac 0).regular) :
    energy M.motion = magnitude (M.residual 0)^2 - magnitude M.approx^2 := by
  have H : (M.residual 0 + M.motion) ⬝ᵥ M.motion = 0 :=
    (M.jac 0).orthogonal hr (M.residual 0) M.predict
  rw [mag_sq, mag_sq, approx, square_expand]
  rw [add_dotProduct] at H
  unfold energy
  linarith

theorem margin {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : (M.jac 0).regular)
    (hm : magnitude M.defect ≤ q*(magnitude (M.residual 0) - magnitude M.approx)) :
    M.cost M.predict ≤ M.cost 0 - (1-q)*energy M.motion := by
  have ht := mag_add M.approx M.defect
  have he : M.approx + M.defect = M.residual M.predict := by unfold defect;abel
  rw [he] at ht
  have H := Curvature.marginDecrease hq hq1 (Real.sqrt_nonneg _) hm ht (M.predicted_gain hr)
  change magnitude (M.residual M.predict)^2 ≤ _ at H
  rw [mag_sq,mag_sq] at H
  exact H
end Model

namespace Scene
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
structure Uniform (X : ℕ → Scene I K O) (n k : ℕ → ℕ) (e : ℕ → Bool)
    (q eta m : ℝ) : Prop where
  q0 : 0 ≤ q
  q1 : q < 1
  e0 : 0 < eta
  e1 : eta ≤ 1
  lower : ∀ i, m ≤ (X i).inputCost
  geometry : ∀ i, (X i).orth ∧ (X i).front
  decode : ∀ i, (X i).recorded (X (i+1)) (n i) (k i) (e i)
  rank : ∀ i, (((X i).model none).jac 0).regular
  feasible : ∀ i, let M := (X i).model none; M.visible M.predict
  bound : ∀ i, let M := (X i).model none
               magnitude M.defect ≤ q*(magnitude (M.residual 0)-magnitude M.approx)
  growth : ∀ i, eta*((X i).inputCost-m) ≤ energy ((X i).model none).motion

variable {X : ℕ → Scene I K O} {n k : ℕ → ℕ} {e : ℕ → Bool} {q eta m : ℝ}

theorem physical_gap (h : Uniform X n k e q eta m) (i : ℕ) :
    (X (i+1)).inputCost - m ≤ (1-(1-q)*eta)*((X i).inputCost-m) := by
  obtain ⟨ho,hf⟩ := h.geometry i
  have hu := (X i).dominates_unit ho hf (h.feasible i) (n i) (k i) (e i)
  have he := ((X i).decoded_step _ ho hf _ _ _ (h.decode i)).2.1
  have hb := ((X i).model none).margin h.q0 h.q1.le (h.rank i) (h.bound i)
  rw [(X i).cost_at_base ho hf] at hb
  exact Curvature.marginGap h.q1.le (he.le.trans (hu.trans hb)) (h.growth i)

theorem geometric_convergence (h : Uniform X n k e q eta m) :
    (∀ i, (X i).inputCost-m ≤ (1-(1-q)*eta)^i*((X 0).inputCost-m)) ∧
    Tendsto (fun i => (X i).inputCost) atTop (𝓝 m) := by
  have hc : 0 ≤ 1-(1-q)*eta := by nlinarith [h.q0,h.e0,h.e1]
  have hs : 1-(1-q)*eta < 1 := by nlinarith [h.q1,h.e0]
  let a := fun i => (X i).inputCost-m
  have hb := Curvature.gapLimit a hc hs (fun i => sub_nonneg.mpr (h.lower i)) (physical_gap h)
  refine ⟨Curvature.gapRate a hc (physical_gap h),?_⟩
  simpa only [a,sub_add_cancel,zero_add] using hb.add_const m

end Scene
end
end OSGProof
