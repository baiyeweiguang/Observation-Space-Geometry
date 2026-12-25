import ChainCert.Core
namespace ChainCert
noncomputable section

theorem rounded_coordinate {u v x a b c H : ℝ} (hu : u≤x) (hv : x≤v)
    (h : 0≤H)
    (he : (v-x)*a+(x-u)*b ≤ (v-u)*(c+H/2*(x-u)*(v-x))) (hne : u<v) :
    min a b ≤ c+H*(v-u)^2/8 := by
  have m : (v-u)*min a b ≤ (v-x)*a+(x-u)*b := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left (min_le_right a b) (sub_nonneg.mpr hu)]
  have t : min a b ≤ c+H/2*(x-u)*(v-x) :=
    le_of_mul_le_mul_left (m.trans he) (by linarith : 0<v-u)
  have r : 4*(x-u)*(v-x) ≤ (v-u)^2 := by nlinarith [sq_nonneg (v+u-2*x)]
  linarith [mul_le_mul_of_nonneg_left r h]

theorem rounding_accum (n : ℕ) (f e : ℕ → ℝ)
    (h : ∀ i,i<n → f (i+1)≤f i+e i) :
    f n ≤ f 0 + ∑ i ∈ Finset.range n, e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n (Nat.lt_succ_self n),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem mesh_bracket {f G g u e : ℝ} (hl : g≤G) (hu : f≤u) (h : G≤f+e) :
    g-e≤f ∧ f≤u := ⟨by linarith,hu⟩

theorem common_scale_lower {A I : Type*} [Fintype I] (F : I → A → ℝ) (l : I → ℝ)
    (h : ∀ i a, l i≤F i a) (a : A) :
    ∑ i, l i ≤ ∑ i, F i a := Finset.sum_le_sum (fun i _ => h i a)

theorem quarter (h C : ℝ) : C*(h/2)^2=C*h^2/4 := by ring

theorem subdivide {a b c d r : ℝ} (hl : a≤r) (hr : b≤r)
    (h : r≤c ∨ r≤d) : max a b≤r ∧ r≤max c d := by
  refine ⟨max_le hl hr,?_⟩
  rcases h with h1|h2
  · exact h1.trans (le_max_left _ _)
  · exact h2.trans (le_max_right _ _)

end
end ChainCert
