import ChainCert.Core
namespace ChainCert
noncomputable section

theorem quotient_tail (D d₁ d₂ W₃ l q e : ℝ)
    (h : (D+d₁+d₂)*(l+q+e)=D*l+(D*q+d₁*l)+W₃) :
    (D+d₁+d₂)*e=W₃-l*d₂-q*(d₁+d₂) := by linear_combination h

theorem divide_error {D r N b m : ℝ} (hd : m≤D) (hm : 0<m)
    (h : D*r=N) (he : |N|≤b) : |r|≤b/m := by
  rw [le_div_iff₀ hm]
  have a : 0<D := hm.trans_le hd
  rw [← h,abs_mul,abs_of_pos a] at he
  nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg r)]

theorem box_product {x y : ℝ} :
    2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem square_majorant {q e B S : ℝ} (h : |q|+|e|≤B) (s : B≤S) :
    (q+e)^2 ≤ S*B := by
  have a := le_trans (abs_add_le q e) h
  have b : 0≤B := (abs_nonneg _).trans a
  nlinarith [sq_abs (q+e),abs_nonneg (q+e),mul_le_mul_of_nonneg_right s b]

theorem signed_error {a e d : ℝ} (h : |e|≤d) :
    -(2*|a| *d)≤2*a*e ∧ 2*a*e≤2*|a| *d := by
  have he : |a*e|≤|a| *d := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩

theorem young {l v t : ℝ} (ht : 0<t) :
    -(t*l^2+(1/t)*v^2)≤2*l*v ∧ 2*l*v≤t*l^2+(1/t)*v^2 := by
  constructor
  · field_simp
    nlinarith [sq_nonneg (t*l+v)]
  · field_simp
    nlinarith [sq_nonneg (t*l-v)]

theorem optical_pair {c l q e d B S t : ℝ} (ht : 0<t) (h1 : t<1)
    (he : |e|≤d) (hb : |q|+|e|≤B) (hs : B≤S) :
    c^2+2*c*(l+q)+(1-t)*l^2-2*|c| *d-(1/t-1)*S*B ≤ (c+l+q+e)^2 ∧
    (c+l+q+e)^2 ≤ c^2+2*c*(l+q)+(1+t)*l^2+2*|c| *d+(1/t+1)*S*B := by
  have g := signed_error (a:=c) he
  have y := young (l:=l) (v:=q+e) ht
  have a := square_majorant hb hs
  have m : 0≤1/t-1 := sub_nonneg.mpr ((le_div_iff₀ ht).2 (by linarith))
  constructor
  · linarith only [g.1,y.1,mul_le_mul_of_nonneg_left a m]
  · linarith only [g.2,y.2,mul_le_mul_of_nonneg_left a (show 0≤1/t+1 by positivity)]

theorem support_touch (c t s : ℝ) :
    c^2+2*c*(0+0)+(1-t)*0^2-2*|c| *0-(s-1)*0 = c^2 := by ring

end
end ChainCert
