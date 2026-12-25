import Track.Depth

/-! Scalar estimates used for the per-view version of the rectangle bound. -/
noncomputable section
namespace Track

theorem mean_anchor {p s a b : ℝ} (hp : 0 ≤ p) (hps : p ≤ 1/2)
    (ha : a ≤ p*(2+b)) (hb : b ≤ p*(2+a)) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hs : p^2 = 5*s^2) :
    a^2+b^2 ≤ (13*s)^2 := by
  have h1 : a ≤ 4*p ∧ b ≤ 4*p := by
    rcases le_total a b with hab|hab
    · have h2 := mul_le_mul_of_nonneg_left hab hp
      have h3 := mul_le_mul_of_nonneg_right hps hb0
      constructor <;> linarith
    · have h2 := mul_le_mul_of_nonneg_left hab hp
      have h3 := mul_le_mul_of_nonneg_right hps ha0
      constructor <;> linarith
  nlinarith [mul_self_le_mul_self ha0 h1.1, mul_self_le_mul_self hb0 h1.2,
    sq_nonneg s]

theorem mean_project {s e t d : ℝ} (hs : s ≤ 1/5) (he : 0 ≤ e)
    (ht : 0 ≤ t) (h1 : t ≤ 13*s+(1+13*s)*e) (h2 : d^2 ≤ 2*t^2) :
    d^2 ≤ 676*s^2+64*e^2 := by
  have h3 : t ≤ 13*s+4*e := by nlinarith
  nlinarith [mul_self_le_mul_self ht h3, sq_nonneg (13*s-4*e)]

theorem mean_sum {r k s v : ℝ} (hr : 0 ≤ r) (hk : k ≤ 5*r)
    (hv : v ≤ 676*r*s^2+64*k*s^2) :
    v ≤ 1024*r*s^2 := by
  linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg s),
    mul_nonneg hr (sq_nonneg s)]

theorem mean_diameter {r eps d a b c f : ℝ} (hr : 0 < r)
    (h1 : a+b ≤ eps) (h2 : c+f ≤ eps)
    (h3 : d^2/(1024*r) - eps ≤ a+f)
    (h4 : d^2/(1024*r) - eps ≤ c+b) :
    d^2 ≤ 2048*r*eps := by
  have h : d^2/(1024*r) ≤ 2*eps := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 1024*r)] at h
  linarith

end Track
