import ChainCert.Core
namespace ChainCert
noncomputable section
open Finset

theorem screening {f p q c d L : ℝ} (h : q-p ≤ d) (hl : L≤c)
    (check : f≤c+d → L≤f+p-q) : L≤f+p-q := by
  by_cases hv : f≤c+d
  · exact check hv
  · linarith

theorem linear_diameter {I : Type*} [Fintype I] (p x : I → ℝ) (hx : ∀ i, |x i|≤1) :
    |∑ i,p i*x i|≤∑ i,|p i| := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx i)

theorem budget {p q a b : ℝ} (h : |p|≤a) (k : |q|≤b) : q-p≤a+b := by
  linarith [(abs_le.mp h).1,(abs_le.mp k).2]

theorem telescope (p f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n,(f i+p i-p (i+1)) = (∑ i ∈ range n,f i)+p 0-p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

theorem dual_lower (p f l : ℕ → ℝ) (n : ℕ) (hp : p 0=p n)
    (h : ∀ i,i<n → l i≤f i+p i-p (i+1)) :
    ∑ i ∈ range n,l i ≤ ∑ i ∈ range n,f i := by
  have b : ∑ i ∈ range n,l i ≤ ∑ i ∈ range n,(f i+p i-p (i+1)) :=
    sum_le_sum (fun i hi => h i (mem_range.mp hi))
  rw [telescope,hp,add_sub_cancel_right] at b
  exact b

theorem dual_gap (p f l u : ℕ → ℝ) (n : ℕ) (hp : p 0=p n)
    (h : ∀ i,i<n → l i≤f i+p i-p (i+1)) :
    (∑ i ∈ range n,u i)-(∑ i ∈ range n,f i) ≤ ∑ i ∈ range n,(u i-l i) := by
  rw [sum_sub_distrib]
  exact sub_le_sub_left (dual_lower p f l n hp h) _

theorem split_gradient (a b : ℝ) :
    a-(a-b)/2 = (a+b)/2 ∧ b+(a-b)/2 = (a+b)/2 := by
  constructor <;> ring

theorem price_optimal (a b p : ℝ) :
    2*((a+b)/2)^2≤(a-p)^2+(b+p)^2 := by
  nlinarith [sq_nonneg (a-b-2*p)]

theorem local_support {f v g h t m : ℝ} (hmin : 0≤m)
    (hs : v+g*t+m*t^2 ≤ f) (hc : g+h=0) :
    v≤f+h*t := by
  have hv : g= -h := by linarith
  rw [hv] at hs
  nlinarith [mul_nonneg hmin (sq_nonneg t)]

theorem shrinking {U L f d t : ℝ} (hb : L+t*d^2≤f)
    (hu : f≤U) (ht : 0<t) : d^2≤(U-L)/t :=
  (le_div_iff₀ ht).mpr (by linarith)

end
end ChainCert
