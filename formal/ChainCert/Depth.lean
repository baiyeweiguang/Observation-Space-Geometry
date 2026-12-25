import ChainCert.Core
namespace ChainCert
noncomputable section

theorem divided_term {c d a b x : ℝ} :
    ((a+b*x)/(c+d*x))^2 = (a+b*x)^2/(c+d*x)^2 := by
  field_simp

theorem cleared_stationary {l r a b : ℝ} (hl : l≠0) (hr : r≠0) :
    a/l^3+b/r^3=0 ↔ a*r^3+b*l^3=0 := by
  field_simp
  simp

theorem reciprocal_identity {s : ℝ} (hs : 0<s) :
    ((s/2-1/4)-5/6)^2 + ((1/(2*s)-1)-1/12)^2 =
      (s+1/s-13/6)^2/4+97/144 := by
  field_simp
  ring

theorem two_minima {s : ℝ} (hs : 0<s) :
    ((s/2-1/4)-5/6)^2 + ((1/(2*s)-1)-1/12)^2 = 97/144 ↔
      s=2/3 ∨ s=3/2 := by
  rw [reciprocal_identity hs]
  constructor
  · intro h
    have a : s+1/s-13/6=0 := by
      have q : (s+1/s-13/6)^2=0 := by linarith
      exact eq_zero_of_pow_eq_zero q
    have e : (s-2/3)*(s-3/2)=0 := by
      field_simp at a
      linarith
    rcases mul_eq_zero.mp e with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem tie_lower {s : ℝ} (hs : 0<s) :
    97/144 ≤ ((s/2-1/4)-5/6)^2 + ((1/(2*s)-1)-1/12)^2 := by
  rw [reciprocal_identity hs]
  linarith [sq_nonneg (s+1/s-13/6)]

theorem switch_cost {A B x d : ℝ} (h : |x-A|≤d) (e : A+d<B) : x<B := by
  linarith [(abs_le.mp h).2]

end
end ChainCert
