import Resolver.Lateral

namespace Resolver
noncomputable section
def gram (l u s : ℝ) := 2*(1+s+s^2+l^2+s*l*u+s^2*u^2)/3
def pen (l u s : ℝ) :=
    (2+(l+u)/50)*gram l u s - (1+s+(l+s*u)/100)^2-((2*l+s*u)/60)^2

theorem pen_id (l u s : ℝ) :
    pen l u s = (s-1)^2/3 + (4/3)*(1+(l+u)/100)*(l^2+(s*u)^2+l*(s*u))
      + ((2*s+1)*((s-1)*l)+(s+2)*((s-1)*(-u)))/150
      - (l+s*u)^2/10000 - (2*l+s*u)^2/3600 := by
  unfold pen gram
  ring

theorem cross_bound {A : ℝ} (hl : 0 ≤ A) (hu : A ≤ 4) (x y : ℝ) :
    -2*(x^2+y^2) ≤ A*(x*y) := by
  have plus : 0 ≤ x^2+y^2 := by positivity
  linarith [mul_nonneg hl (sq_nonneg (x+y)),mul_le_mul_of_nonneg_right hu plus]

theorem gram_floor {s : ℝ} (hs : 7/8 ≤ s) (l u : ℝ) :
    (l^2+u^2)/4 ≤ l^2+(s*u)^2+l*(s*u) := by
  have h : 1/2 ≤ s^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg u),sq_nonneg (l+s*u),sq_nonneg l]

theorem gram_pos {s : ℝ} (hs : 7/8 ≤ s) (l u : ℝ) : 0 < gram l u s := by
  unfold gram
  linarith [gram_floor hs l u,sq_nonneg s,sq_nonneg l,sq_nonneg u]

set_option maxHeartbeats 600000 in
theorem pen_margin {l u s : ℝ} (hs : 7/8 ≤ s) (ht : s ≤ 9/8)
    (hl : -(1/8) ≤ l) (hu : -(1/8) ≤ u) :
    ((s-1)^2+l^2+u^2)/4 ≤ pen l u s := by
  rw [pen_id]
  have w := gram_floor hs l u
  have hw : 0 ≤ l^2+(s*u)^2+l*(s*u) := by linarith [sq_nonneg l,sq_nonneg u]
  have coef : 99/100 ≤ 1+(l+u)/100 := by linarith
  have h1 := cross_bound (A:=2*s+1) (by linarith) (by linarith) (s-1) l
  have h2 := cross_bound (A:=s+2) (by linarith) (by linarith) (s-1) (-u)
  have h3 : (l+s*u)^2 ≤ 4*(l^2+(s*u)^2+l*(s*u)) := by nlinarith [sq_nonneg (l+s*u)]
  have h4 : (2*l+s*u)^2 ≤ 4*(l^2+(s*u)^2+l*(s*u)) := by nlinarith [sq_nonneg (s*u)]
  linarith [mul_le_mul_of_nonneg_right coef hw,sq_nonneg (s-1),sq_nonneg l,sq_nonneg u]

theorem pen_zero : pen 0 0 1 = 0 := by norm_num [pen,gram]

theorem pen_only {l u s : ℝ} (hs : 7/8 ≤ s) (ht : s ≤ 9/8)
    (hl : -(1/8) ≤ l) (hu : -(1/8) ≤ u) (he : pen l u s = 0) :
    l=0 ∧ u=0 ∧ s=1 := by
  have w := pen_margin hs ht hl hu
  have h1 : l^2=0 := by linarith [sq_nonneg l,sq_nonneg u,sq_nonneg (s-1)]
  have h2 : u^2=0 := by linarith [sq_nonneg l,sq_nonneg u,sq_nonneg (s-1)]
  have h3 : (s-1)^2=0 := by linarith [sq_nonneg (s-1)]
  exact ⟨sq_eq_zero_iff.mp h1,sq_eq_zero_iff.mp h2,sub_eq_zero.mp (sq_eq_zero_iff.mp h3)⟩

end
end Resolver
