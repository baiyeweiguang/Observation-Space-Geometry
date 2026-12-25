import ChainCert.Dual
namespace ChainCert
noncomputable section
open Finset
variable {X : Type*}

/-- Competitors outside a local residual budget need no private coordinates in the proof. -/
theorem screened_chain (n : ℕ) (f p : ℕ → X → ℝ) (u l b : ℕ → ℝ)
    (terminal : ∀ x,p 0 x=p n x) (price : ∀ i,i<n → ∀ x,p (i+1) x-p i x≤b i)
    (cap : ∀ i,i<n → l i≤u i)
    (verify : ∀ i,i<n → ∀ x,f i x≤u i+b i → l i≤f i x+p i x-p (i+1) x) (z : X) :
    ∑ i ∈ range n,l i ≤ ∑ i ∈ range n,f i z := by
  apply dual_lower (fun i => p i z) (fun i => f i z) l n (terminal z)
  intro i hi
  exact screening (price i hi z) (cap i hi) (verify i hi z)

theorem feasible_gap (n : ℕ) (f : ℕ → X → ℝ) (l u : ℕ → ℝ) (w : X)
    (lower : ∀ z,∑ i ∈ range n,l i ≤ ∑ i ∈ range n,f i z)
    (upper : ∀ i,i<n → f i w≤u i) (x : X) :
    (∑ i ∈ range n,f i w)-(∑ i ∈ range n,f i x) ≤ ∑ i ∈ range n,(u i-l i) := by
  rw [sum_sub_distrib]
  exact sub_le_sub (sum_le_sum (fun i hi => upper i (mem_range.mp hi))) (lower x)

theorem profile_decision {F : X → ℝ} {s : X} {l u : ℝ} (h : ∀ x,F x≤u → l≤F x)
    (a : F s=u) (b : l≤u) (x : X) : F s-F x ≤ u-l := by
  by_cases k : F x≤u
  · linarith [h x k]
  · linarith

theorem price_on_tile {F : X → ℝ} (s : X) (v : X → ℝ) (p q : X → ℝ)
    (h : ∀ x,F s+v x≤F x) (g : ∀ x,v x+p x-q x=0) (x : X) :
    F s ≤ F x+p x-q x := by linarith [h x,g x]

theorem duality_witness {F : X → ℝ} (s : X) (lower : ℝ)
    (h : ∀ x,lower≤F x) (k : F s≤lower) :
    ∀ x,F s≤F x := fun x => k.trans (h x)

theorem finite_witness_gap :
    ((2723710602567060672023606:ℝ) - 2723710602567060618032872) / 2^98 <
    171 / 10^24 := by norm_num

end
end ChainCert
