import Circuit.Core

namespace Circuit
noncomputable section

theorem strip_ratio (a : ℝ) :
    (1+6*a^2+6/25)/(4*(1+2*a^2-2/25)^3)<2/5 := by
  have h : 0<1+2*a^2-2/25 := by nlinarith [sq_nonneg a]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg a,show 0≤a^4 by positivity,show 0≤a^6 by positivity]

theorem strip_maps (x y : ℝ) (hx : |x|≤8*(7/576)) (hy : |y|≤2/5*(1/5)) :
    |x+y| < 1/5 := by linarith [abs_add_le x y]

theorem alias_bound {d : ℕ} (u : Fin (d+1) → ℝ) (e : ℝ)
    (h : ∀ i, |u i|≤2*e) : |∑ i,u i|≤2*(d+1:ℝ)*e := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem secant_step (x y D a err e : ℝ) (hd : D=a*(x-y)) (h : 400≤a ∧ a≤800)
    (he : |err|≤e) :
    |(x-(D+err)/600)-y| ≤ |x-y|/3+e/600 := by
  rw [hd,show x-(a*(x-y)+err)/600-y = (1-a/600)*(x-y)-err/600 by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<600)]
  have hc : |1-a/600|≤1/3 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact add_le_add (by nlinarith [abs_nonneg (x-y)])
    (div_le_div_of_nonneg_right he (by norm_num))

theorem clip (x y a b : ℝ) (h : a≤y ∧ y≤b) :
    |max a (min b x) - y| ≤ |x-y| := by
  rw [max_def,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;>
    linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem geometric_error (u : ℕ → ℝ) (e : ℝ) (he : 0≤e)
    (h : u 0 ≤ 1/12) (hs : ∀ i, u (i+1) ≤ u i/3+e/600) (j : ℕ) :
    u j ≤ (1/3)^j/12+e/400 := by
  induction j with
  | zero => rw [pow_zero]; linarith
  | succ i ih => rw [pow_succ]; linarith [hs i]

theorem final_cost (m y z r e : ℝ) (h : |z-y|≤e) (hl : m≤y)
    (hu : y≤m+400*r^2) : |z-m|≤e+400*r^2 := by
  have := abs_le.mp h
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg r]

end
end Circuit
