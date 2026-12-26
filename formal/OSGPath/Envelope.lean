import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace OSG.Envelope
variable {m : Type} [Fintype m]

def loss (x v : m → ℝ) (t : ℝ) :=
  ((x-t • v) ⬝ᵥ (x-t • v))/2

theorem expansion (x v : m → ℝ) (t : ℝ) :
    loss x v t = loss x v 1 + (1-t)*(v ⬝ᵥ x) + (t^2-1)*(v ⬝ᵥ v)/2 := by
  simp only [loss,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x v]
  ring

/-- Only the two mutual comparisons are needed. There is no rank, topology
or continuity assumption on the feasible set. -/
theorem secant (x y v : m → ℝ) (a b : ℝ) (hab : a < b) (hb : b ≤ 1)
    (ha : loss x v a ≤ loss y v a) (hk : loss y v b ≤ loss x v b) :
    let d := v ⬝ᵥ y - v ⬝ᵥ x
    0 ≤ d ∧ (1-b)*d ≤ loss x v 1 - loss y v 1 ∧
    loss x v 1 - loss y v 1 ≤ (1-a)*d ∧ loss y v 1 ≤ loss x v 1 := by
  rw [expansion x v a, expansion y v a] at ha
  rw [expansion y v b, expansion x v b] at hk
  dsimp only
  have h : 0 ≤ (b-a)*(v ⬝ᵥ y - v ⬝ᵥ x) := by linarith
  have hd := nonneg_of_mul_nonneg_right h (sub_pos.mpr hab)
  exact ⟨hd,by linarith,by linarith,by
    linarith [mul_nonneg (sub_nonneg.mpr hb) hd]⟩

/-- Difference of the upper and lower sums on a finite partition.
The telescoping sum of slope increments is the total variation. -/
theorem mesh (t p : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (ht : ∀ i < N, t (i+1)-t i ≤ δ)
    (hp : ∀ i < N, p i ≤ p (i+1)) :
    (∑ i ∈ Finset.range N, (1-t i)*(p (i+1)-p i)) -
    (∑ i ∈ Finset.range N, (1-t (i+1))*(p (i+1)-p i)) ≤ δ*(p N-p 0) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub p, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Finset.mem_range.mp hi
  linarith only [mul_le_mul_of_nonneg_right (ht i h) (sub_nonneg.mpr (hp i h))]
end OSG.Envelope
