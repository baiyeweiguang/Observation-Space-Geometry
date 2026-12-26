import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
namespace OSG.Curvature
open Matrix Filter
open scoped Topology
variable {m n : Type} [Fintype m] [Fintype n]

/-- Pairing one column of the changing Jacobian with the moving residual. -/
theorem pairing (j s : ℝ → m → ℝ) (dj ds : m → ℝ) (t : ℝ)
    (hj : ∀ i, HasDerivAt (fun u => j u i) (dj i) t)
    (hs : ∀ i, HasDerivAt (fun u => s u i) (ds i) t) :
    HasDerivAt (fun u => j u ⬝ᵥ s u) (dj ⬝ᵥ s t + j t ⬝ᵥ ds) t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum
    (u := Finset.univ) (fun i _ => (hj i).fun_mul (hs i))

/-- At zero residual a second differentiation cancels every derivative of J'
against s. The factor two comes from the two mixed terms. -/
theorem acceleration (j s dj ds : ℝ → m → ℝ) (ddj dds : m → ℝ) (t : ℝ)
    (hj : ∀ᶠ u in 𝓝 t, ∀ i, HasDerivAt (fun r => j r i) (dj u i) u)
    (hs : ∀ᶠ u in 𝓝 t, ∀ i, HasDerivAt (fun r => s r i) (ds u i) u)
    (hj' : ∀ i, HasDerivAt (fun r => dj r i) (ddj i) t)
    (hs' : ∀ i, HasDerivAt (fun r => ds r i) (dds i) t)
    (h0 : s t = 0) (hg : ∀ᶠ u in 𝓝 t, j u ⬝ᵥ s u = 0) :
    j t ⬝ᵥ dds + 2 * (dj t ⬝ᵥ ds t) = 0 := by
  have he : ∀ᶠ u in 𝓝 t, dj u ⬝ᵥ s u + j u ⬝ᵥ ds u = 0 := by
    filter_upwards [hj, hs, eventually_eventually_nhds.mpr hg] with u h1 h2 h3
    exact (pairing j s _ _ u h1 h2).unique
      ((hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq h3)
  have h := ((pairing dj s ddj _ t hj' hs.self_of_nhds).fun_add
    (pairing j ds _ dds t hj.self_of_nhds hs')).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
  rw [h0, dotProduct_zero, zero_add] at h
  rw [← h]
  ring

theorem projected [DecidableEq n] (J : Matrix m n ℝ) (B : Matrix n n ℝ)
    (h : B * (Jᵀ * J) = 1) (hs : Bᵀ = B) :
    let P := J * B * Jᵀ
    Pᵀ = P ∧ P * J = J ∧ P * P = P := by
  dsimp only
  have e : J * B * Jᵀ * J = J := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨by simp only [transpose_mul, transpose_transpose, hs, Matrix.mul_assoc], e, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e]

/-- Acceleration gap in the tangent space, tested against all tangent vectors. -/
theorem shape (J : Matrix m n ℝ) (a c u : n → ℝ) (k s : m → ℝ)
    (D : Matrix m n ℝ)
    (ha : Jᵀ *ᵥ (J *ᵥ a + k) = -(2:ℝ) • (Dᵀ *ᵥ s))
    (hc : Jᵀ *ᵥ (J *ᵥ c + k) = 0) :
    (J *ᵥ u) ⬝ᵥ (J *ᵥ (a-c)) = -2 * ((D *ᵥ u) ⬝ᵥ s) := by
  have h : Jᵀ *ᵥ (J *ᵥ (a-c)) = -(2:ℝ) • (Dᵀ *ᵥ s) := by
    rw [mulVec_sub, show J *ᵥ a - J *ᵥ c = (J *ᵥ a + k) - (J *ᵥ c + k) by abel,
      mulVec_sub, ha, hc, sub_zero]
  have he := congrArg (fun x => x ⬝ᵥ u) h
  simp only [mulVec_transpose, ← dotProduct_mulVec, smul_dotProduct, smul_eq_mul] at he
  rw [dotProduct_comm, he, dotProduct_comm s]

/-- Splitting of an ambient second derivative into its two orthogonal parts. -/
theorem split (J : Matrix m n ℝ) (a c : n → ℝ) (k : m → ℝ)
    (hc : Jᵀ *ᵥ (J *ᵥ c + k) = 0) :
    (J *ᵥ a + k) ⬝ᵥ (J *ᵥ a + k) =
    (J *ᵥ c + k) ⬝ᵥ (J *ᵥ c + k) + (J *ᵥ (a-c)) ⬝ᵥ (J *ᵥ (a-c)) := by
  have h : (J *ᵥ c + k) ⬝ᵥ (J *ᵥ (a-c)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hc, zero_dotProduct]
  rw [show J *ᵥ a + k = J *ᵥ c + k + J *ᵥ (a-c) by rw [mulVec_sub]; abel,
      add_dotProduct,dotProduct_add,dotProduct_add (J *ᵥ (a-c)),h,
      dotProduct_comm (J *ᵥ (a-c)) (J *ᵥ c + k),h,add_zero,zero_add]

/-- Explicit loss of strict minimality along a normal target. -/
theorem bifurcation (x u : ℝ) :
    (x^2 + (x^2/2-u)^2)/2 = (x^2-2*(u-1))^2/8 + u - 1/2 := by ring
end OSG.Curvature

