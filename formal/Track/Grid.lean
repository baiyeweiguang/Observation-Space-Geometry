import Track.Depth

/-! Quantities used in the finite constructions, with no minimizer
smoothness hypothesis. -/
noncomputable section
namespace Track

theorem linear_cancel {x l r p f a b C : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hlt : l < r)
    (ha : a ≤ f+p*(l-x)+C*(l-x)^2)
    (hb : b ≤ f+p*(r-x)+C*(r-x)^2) :
    ((r-x)*a+(x-l)*b)/(r-l) ≤ f+C*(x-l)*(r-x) := by
  rw [div_le_iff₀ (by linarith : 0 < r-l)]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]

theorem cell_error {x l r C h f y : ℝ}
    (hc : 0 ≤ C) (hl : l ≤ r) (hh : r-l ≤ h)
    (hy : y ≤ f+C*(x-l)*(r-x)) :
    y ≤ f+C*h^2/4 := by
  have hw : (r-l)^2 ≤ h^2 := by
    nlinarith
  have hu : (x-l)*(r-x) ≤ h^2/4 := by
    nlinarith [sq_nonneg (2*x-l-r)]
  linarith [mul_le_mul_of_nonneg_left hu hc]

theorem lower_node {x l r a b y : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hlt : l < r)
    (he : ((r-x)*a+(x-l)*b)/(r-l) ≤ y) : a ≤ y ∨ b ≤ y := by
  rw [div_le_iff₀ (by linarith : 0 < r-l)] at he
  by_contra! hn
  rcases lt_or_eq_of_le hl with h|h
  · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hn.2),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hn.1.le)]
  · subst x
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hn.1)]

theorem three_steps {f x y z C h : ℝ}
    (hx : x ≤ f+C*h^2/4) (hy : y ≤ x+C*h^2/4) (hz : z ≤ y+C*h^2/4) :
    z ≤ f+3*C*h^2/4 := by linarith

theorem stable_guard {x y η Z h : ℝ}
    (hx : η ≤ x) (hd : |y-x| ≤ 3*Z*h) (hm : 6*Z*h ≤ η) :
    η/2 ≤ y := by
  linarith [(abs_le.mp hd).1]

theorem nearby_support {f m g a c H C d h err : ℝ}
    (hd : 0 ≤ d) (hh : d ≤ h) (hc : 0 ≤ C) (hhc : H ≤ C)
    (he : f ≤ m+err) (hf : |f-(a+g)| ≤ H*d^2)
    (ht : c = a+g+C*d^2) :
    c ≤ m+err+2*C*h^2 := by
  have h1 := (abs_le.mp hf).1
  have h2 := mul_le_mul_of_nonneg_right hhc (sq_nonneg d)
  have h3 : d^2 ≤ h^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h3 hc]

theorem slope_distance {x y p q a b : ℝ} (h : a-b ≤ (p-q)*(x-y)) :
    a-b ≤ ((x+p)-(y+q))^2/4 := by
  nlinarith [sq_nonneg ((x-y)-(p-q))]

/-- The 3-by-3 point block creates an outer product for each pair.
One scalar component of its matrix-vector action can be contracted first. -/
theorem schur_apply {I : Type*} [Fintype I] (u v x : I → ℝ) (i : I) :
    (∑ j, (u i * v j) * x j) = u i * ∑ j, v j * x j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Track
