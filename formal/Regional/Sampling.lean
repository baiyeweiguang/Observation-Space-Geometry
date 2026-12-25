import Regional.Core

/-! Atomic CDF reduction for a fixed finite data set and merge of
independent exponential priorities. The probabilistic bound is on paper. -/
noncomputable section
namespace Regional
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem layer_sum (w : I → ℝ) (c : J → ℝ) (u : I → J → ℝ) :
    (∑ i, w i * ∑ j, c j * u i j) =
      ∑ j, c j * ∑ i, w i * u i j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem layer_control (w v : I → ℝ) (c : J → ℝ) (u : I → J → ℝ)
    (f : I → ℝ) (rep : ∀ i, f i = ∑ j, c j * u i j)
    (hc : ∀ j, 0 ≤ c j) {d M : ℝ} (hd : 0 ≤ d) (hm : ∑ j, c j ≤ M)
    (h : ∀ j, |(∑ i, w i*u i j) - ∑ i, v i*u i j| ≤ d) :
    |(∑ i, w i*f i) - ∑ i, v i*f i| ≤ M*d := by
  have h1 := weighted_error c (fun j => ∑ i, w i*u i j)
    (fun j => ∑ i, v i*u i j) (fun _ => d) hc h
  rw [← sum_mul] at h1
  simp_rw [rep]
  rw [layer_sum w c u,layer_sum v c u]
  exact h1.trans (mul_le_mul_of_nonneg_right hm hd)

theorem priority_union {A B : Type*} (f : A → ℝ) (g : B → ℝ)
    (x : A) (y : B) (hx : ∀ u, f x ≤ f u) (hy : ∀ v, g y ≤ g v) :
    (∀ u, min (f x) (g y) ≤ f u) ∧ (∀ v, min (f x) (g y) ≤ g v) ∧
    (min (f x) (g y) = f x ∨ min (f x) (g y) = g y) := by
  refine ⟨fun u => (min_le_left _ _).trans (hx u),
    fun v => (min_le_right _ _).trans (hy v), ?_⟩
  exact min_choice _ _

theorem priority_tree (a b c : ℝ) :
    min (min a b) c = min a (min b c) := min_assoc _ _ _

theorem priority_rescale {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    min (a/c) (b/c) = min a b / c := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

theorem symmetric_gap {a b c d : ℝ}
    (h : d < |a-b|) (g : |a-c| ≤ d/2) : d/2 < |c-b| := by
  by_contra! u
  have v := abs_le.mp g
  have w := abs_le.mp u
  exact (not_le.mpr h) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem approximation_regret {A : Type*} [Nonempty A] {f g : A → ℝ}
    (hf : NN f) (hg : NN g) {e d : ℝ} (h : ∀ i, |f i-g i| ≤ e)
    (x : A) (hx : g x ≤ iInf g+d) : f x ≤ iInf f+2*e+d := by
  have hu := (abs_le.mp (hide_error hf hg h)).1
  linarith only [hu,hx,(abs_le.mp (h x)).2]

theorem one_sided_regret {A : Type*} [Nonempty A] {f g : A → ℝ}
    (hg : NN g) {e d : ℝ} (h : ∀ i, f i ≤ g i ∧ g i ≤ f i+e)
    (x : A) (hx : g x ≤ iInf g+d) : f x ≤ iInf f+e+d := by
  have hu := compare (g := f) (e := e) hg (fun i => ⟨i,(h i).2⟩)
  linarith only [hu,hx,(h x).1]

end Regional
