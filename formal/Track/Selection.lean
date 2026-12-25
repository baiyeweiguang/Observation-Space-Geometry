import Track.Depth

/-! Scalar inequalities for the deterministic construction with convex
mixtures. The projection and strong-convexity inequalities are hypotheses.
The weighted telescoping argument is verified for arbitrary run length. -/
noncomputable section
namespace Track

theorem target_square (x z p u : ℝ) :
    (x-u)^2/2 + p*(x-z) ≥ (z-u)^2/2 - ((z+p)-u)^2/2 := by
  nlinarith [sq_nonneg (x-u+p)]

theorem clip_distance {a x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 1) :
    (max (-1) (min 1 a) - x)^2 ≤ (a-x)^2 := by
  rcases le_total 1 a with h|h
  · rw [min_eq_left h, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-1) a with g|g
  · rw [max_eq_right g]
  rw [max_eq_left g]
  nlinarith

/-- d and e are squared distances, v is the gradient pairing,
and G is the squared norm bound. Projection has been scaled by (t+1)^2. -/
theorem selection_step {t d e v G f : ℝ} (ht : 1 ≤ t)
    (hG : 0 ≤ G) (hsc : f ≤ v-d/2)
    (hproj : (t+1)^2*e ≤ (t+1)^2*d-4*(t+1)*v+4*G) :
    t*f ≤ t*(t-1)*d/4 - t*(t+1)*e/4 + G := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t+1)
  have h1 := mul_le_mul_of_nonneg_left hsc
    (show 0 ≤ (t+1)*t from mul_nonneg (by linarith) (by linarith))
  have h2 := mul_le_mul_of_nonneg_left hproj (show 0 ≤ t by linarith)
  linarith only [h1,h2,hG]

/-- Iterates start at index 0, with actual weights i+1. -/
theorem selection_sum (f D : ℕ → ℝ) (G : ℝ)
    (hstep : ∀ i : ℕ, ((i:ℝ)+1)*f i ≤
      ((i:ℝ)+1)*i*D i/4 - ((i:ℝ)+1)*(i+2)*D (i+1)/4 + G) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)+1)*f i) + (n:ℝ)*(n+1)*D n/4 ≤ (n:ℝ)*G := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [hstep n]

theorem weight_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)+1)) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem selection_gap {T G h a b f : ℝ} (ht : 0 < T)
    (h1 : a ≤ T*G)
    (h2 : T*(T+1)/2*(f-h) ≤ a)
    (h3 : 2*G/(T+1) ≤ b) :
    f ≤ h+b := by
  rw [div_le_iff₀ (by linarith : 0 < T+1)] at h3
  apply le_of_mul_le_mul_left _ (by positivity : 0 < T*(T+1))
  linarith [mul_le_mul_of_nonneg_left h3 ht.le]

end Track
