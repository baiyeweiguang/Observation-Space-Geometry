import Profile.Core
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Countably indexed spectral tails. Majorants are already weighted by outer radii. -/
noncomputable section
namespace Profile
variable {I : Type*}

theorem weighted_tail (b y : I → ℝ) (d : I → ℕ) (D : ℕ) {ρ B : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hb : ∀ i, 0 ≤ b i) (hs : Summable b)
    (hm : ∑' i, b i ≤ B) (hy : ∀ i, |y i| ≤ ρ ^ d i * b i)
    (high : ∀ i, y i ≠ 0 → D+1 ≤ d i) :
    |∑' i, y i| ≤ ρ ^ (D+1) * B := by
  have h : ∀ i, ‖y i‖ ≤ ρ ^ (D+1) * b i := by
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : y i = 0
    · rw [hi,abs_zero]
      exact mul_nonneg (pow_nonneg hr _) (hb i)
    exact (hy i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr hr' (high i hi)) (hb i))
  have hg := hs.mul_left (ρ ^ (D+1))
  have hf := Summable.of_nonneg_of_le (fun i => norm_nonneg (y i)) h hg
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum h hg).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg hr _)

theorem spectral_cut (b y : I → ℝ) (d : I → ℕ) (D : ℕ) (s : Finset I)
    {ρ B : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hb : ∀ i, 0 ≤ b i)
    (hs : Summable b) (hm : ∑' i, b i ≤ B) (hy : ∀ i, |y i| ≤ ρ ^ d i * b i)
    (cut : ∀ i, i ∉ s → D+1 ≤ d i) :
    |(∑' i, y i)-(∑ i ∈ s, y i)| ≤ ρ ^ (D+1) * B := by
  classical
  let z := fun i => if i ∈ s then y i else 0
  have hz : HasSum z (∑ i ∈ s, y i) := by
    simpa [z] using (hasSum_sum_of_ne_finset_zero (s:=s) (f:=z)
      (fun i hi => by simp [z,hi]))
  have hys : Summable y := by
    apply Summable.of_abs
    apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ hs
    intro i
    exact (hy i).trans (mul_le_of_le_one_left (hb i) (pow_le_one₀ hr hr'))
  rw [← hz.tsum_eq,← hys.tsum_sub hz.summable]
  refine weighted_tail b _ d D hr hr' hb hs hm ?_ ?_
  · intro i
    by_cases hi : i ∈ s
    · simp only [z,if_pos hi,sub_self,abs_zero]
      exact mul_nonneg (pow_nonneg hr _) (hb i)
    simpa [z,hi] using hy i
  intro i hn
  apply cut i
  intro hi
  exact hn (by simp [z,hi])

theorem product_weight {x y ρ : ℝ} (a j b : ℕ)
    (hx : |x| ≤ ρ ^ a) (hy : |y| ≤ (ρ ^ b)^j) :
    |x*y| ≤ ρ ^ (a+b*j) := by
  rw [abs_mul,pow_add,pow_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem double_precision {ρ L r e : ℝ} (n : ℕ) (hL : 0 ≤ L)
    (he : |e| ≤ r * ρ^(n+1)) :
    L/2*e^2 ≤ L/2*r^2 * ρ^(2*n+2) := by
  have h : e^2 ≤ (r*ρ^(n+1))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ L/2 by positivity)).trans
  rw [mul_pow,← pow_mul,show (n+1)*2=2*n+2 by omega]
  exact le_of_eq (by ring)

end Profile
