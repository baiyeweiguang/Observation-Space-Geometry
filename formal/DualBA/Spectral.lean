import DualBA.Core
namespace DualBA
noncomputable section

theorem copy_norm (x : ℝ) : x^2+(-x)^2=2*x^2 := by ring

theorem two_sided {a b e rho : ℝ} (hr : 0 ≤ rho) (h : |e| ≤ rho*a*b) :
    (1-rho)*(a^2+b^2) ≤ a^2+b^2+2*e ∧
    a^2+b^2+2*e ≤ (1+rho)*(a^2+b^2) := by
  have m := mul_nonneg hr (sq_nonneg (a-b))
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem block_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {rho : ℝ}
    (h : ∀ i ∈ s, (1-rho)*a i ≤ b i ∧ b i ≤ (1+rho)*a i) :
    (1-rho)*(∑ i ∈ s, a i) ≤ ∑ i ∈ s, b i ∧ ∑ i ∈ s, b i ≤ (1+rho)*(∑ i ∈ s, a i) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (h i hi).1,Finset.sum_le_sum fun i hi => (h i hi).2⟩

theorem spectral_step {m L x : ℝ} (hm : 0 < m) (hL : m ≤ L)
    (hl : 2/L ≤ x) (hu : x ≤ 2/m) :
    |1-(m*L/(m+L))*x| ≤ (L-m)/(L+m) := by
  have hp : 0 < L := by linarith
  have a := (div_le_iff₀ hp).mp hl
  have b := (le_div_iff₀ hm).mp hu
  rw [add_comm L m,abs_le]
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_left b hp.le]
  · field_simp
    linarith [mul_le_mul_of_nonneg_left a hm.le]

theorem preconditioned {rho x : ℝ} (h1 : 1-rho ≤ x) (h2 : x ≤ 1+rho) :
    |1-x| ≤ rho := by rw [abs_le]; constructor <;> linarith

theorem contraction {rho : ℝ} (h : 0 ≤ rho) (e : ℕ → ℝ) (f : ℝ)
    (step : ∀ n, e (n+1) ≤ rho*e n+(1-rho)*f) (k : ℕ) :
    e k ≤ rho^k*(e 0-f)+f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith [step k,mul_le_mul_of_nonneg_left ih h]

theorem grid_budget {F G H d g : ℝ} (global : F ≤ G) (grid : G ≤ H)
    (rounded : H ≤ F+d+g) (stationary : g = 0) :
    0 ≤ G-F ∧ G-F ≤ d := by
  constructor <;> linarith

end
end DualBA
