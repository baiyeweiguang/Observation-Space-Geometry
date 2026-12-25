import Track.Depth

/-! Scalar estimates in the moving-anchor construction. Geometry supplies
the norm inequalities used below. All variables are real. -/
noncomputable section
namespace Track

theorem nearest_floor {δ L z d : ℝ} (hL : 0 < L)
    (hsep : δ ≤ 2*d) (h : d ≤ L*z) : δ/(2*L) ≤ z := by
  rw [div_le_iff₀ (by positivity : 0 < 2*L)]
  nlinarith

theorem compact_floor {δ L z t d : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hsep : δ ≤ 2*d) (hbase : 1-t ≤ t*d) (h : d ≤ L*z) :
    δ/((δ+2)*L) ≤ t*z := by
  rw [div_le_iff₀ (by positivity : 0 < (δ+2)*L)]
  have hl : t*d ≤ t*(L*z) := mul_le_mul_of_nonneg_left h ht
  have ha : δ*t ≤ 2*(t*(L*z)) := by
    nlinarith [mul_le_mul_of_nonneg_right hsep ht]
  have hb : δ*(1-t) ≤ δ*(t*(L*z)) :=
    mul_le_mul_of_nonneg_left (hbase.trans hl) hδ.le
  linarith

theorem perturbed_positive {z e : ℝ} (hz : 0 < z) (he : |e| ≤ 1/2) :
    0 < z*(1+e) := by
  have h := (abs_le.mp he).1
  exact mul_pos hz (by linarith)

theorem project_delta (x a b : ℝ) (h : 0 < 1 + b) :
    (x+a)/(1+b) - x = (a-x*b)/(1+b) := by
  field_simp
  ring

theorem project_remainder (p q b : ℝ) (h : 0 < 1+b) :
    p/(1+b) - q = (p-q) - b*(p/(1+b)) := by
  field_simp
  ring

theorem projected_size {d A L x b : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ A) (hl : 0 ≤ L) (hb : |b| ≤ 1/2)
    (hs : |x| ≤ L*A*d) : |x/(1+b)| ≤ 2*L*A*d := by
  have h : (1:ℝ)/2 ≤ 1+b := by linarith [(abs_le.mp hb).1]
  rw [abs_div, abs_of_pos (by linarith : 0 < 1+b), div_le_iff₀ (by linarith : 0 < 1+b)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*L*A*d)]

theorem projected_error {d A L x z b : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ A)
    (hp : |x| ≤ L*A*d^2) (hz : |z| ≤ 2*L*A*d) (hb : |b| ≤ A*d) :
    |x - b*z| ≤ L*(A+2*A^2)*d^2 := by
  calc
    _ ≤ |x| + |b*z| := abs_sub _ _
    _ ≤ L*A*d^2 + A*d*(2*L*A*d) := by
      rw [abs_mul]
      exact add_le_add hp (mul_le_mul hb hz (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem residual_growth {g F F' M Q R D d : ℝ}
    (hF : F' - F - g ≤ 2*R+D^2)
    (hR : R ≤ M*Q*d^2) (hD : D^2 ≤ (2*Q*d)^2) :
    F' ≤ F+g+(2*M*Q+4*Q^2)*d^2 := by
  linarith

theorem global_pad {d h C G M : ℝ} (hh : 0 < h) (hd : h ≤ d)
    (hg : 0 ≤ G) (hm : 0 ≤ M) (hc : M+G*h ≤ C*h^2) :
    M ≤ C*d^2-G*d := by
  have hC : 0 ≤ C := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn (sq_pos_of_pos hh)
    nlinarith
  have hcg : G ≤ C*h := by
    apply le_of_mul_le_mul_right _ hh
    linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ C*d+(C*h-G) from add_nonneg (mul_nonneg hC (hh.le.trans hd)) (sub_nonneg.mpr hcg))
  linarith

/-- Strict thresholds avoid an attainment assumption at the anchor pose. -/
theorem support_envelope {S X : Type*}
    (ok : S → X → Prop) (f : S → X → ℝ) (m : S → ℝ) (a : S → X → S → ℝ)
    (hl : ∀ s x t, ok s x → m t ≤ a s x t)
    (he : ∀ s x, ok s x → a s x s = f s x)
    (hd : ∀ s r, m s < r → ∃ x, ok s x ∧ f s x < r)
    (t : S) (r : ℝ) :
    m t < r ↔ ∃ s x, ok s x ∧ a s x t < r := by
  constructor
  · intro h
    obtain ⟨x,hx,hf⟩ := hd t r h
    exact ⟨t,x,hx,by rwa [he t x hx]⟩
  · rintro ⟨s,x,hx,hs⟩
    exact lt_of_le_of_lt (hl s x t hx) hs

end Track
