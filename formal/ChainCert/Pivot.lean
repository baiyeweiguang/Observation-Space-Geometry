import ChainCert.Core
namespace ChainCert
noncomputable section

def quad (a b c x : ℝ) := a*x^2+2*b*x+c

theorem completion {p : ℝ} (b x c : ℝ) (h : 0<p) :
    quad p b c x = (c-b^2/p) + p*(x+b/p)^2 := by
  unfold quad
  field_simp
  ring

theorem pivot_bound {p : ℝ} (b x c : ℝ) (h : 0<p) :
    c-b^2/p ≤ quad p b c x := by
  rw [completion _ _ _ h]
  exact le_add_of_nonneg_right (by positivity)

theorem pivot_exact {p : ℝ} (b c : ℝ) (h : 0<p) :
    quad p b c (-b/p)=c-b^2/p := by
  rw [completion _ _ _ h]
  rw [neg_div]
  ring

theorem box_tilt {a p x : ℝ} (b c m : ℝ) (h : a≤p) (hx : |x|≤1) :
    quad p (b-m) (c-(p-a)-2*|m|) x ≤ quad a b c x := by
  have hw : x^2≤1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hv : -|m|≤m*x := by
    have u : |m*x|≤|m| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    exact (abs_le.mp u).1
  unfold quad
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw)]

theorem loaded_elimination {a p x : ℝ} (b c m : ℝ) (h : a≤p) (hp : 0<p)
    (hx : |x|≤1) :
    c-(p-a)-2*|m|-(b-m)^2/p ≤ quad a b c x :=
  (pivot_bound _ _ _ hp).trans (box_tilt _ _ _ h hx)

theorem row_feasible {f z k s : ℝ} (h : |z|≤s) (hk : 0≤k) (hw : |f|+k*s≤1) :
    |f+k*z|≤1 := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hk]
  linarith [mul_le_mul_of_nonneg_left h hk]

theorem cross_round (e x y : ℝ) :
    |2*e*x*y|≤|e| *(x^2+y^2) := by
  have h : 2*|x| *|y|≤x^2+y^2 := by
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg e)]

theorem vertex_check {a b c x d : ℝ} (ha : 0≤a) (hx : |x|≤1)
    (hl : quad a b c (-1)≤d) (hr : quad a b c 1≤d) :
    quad a b c x≤d := by
  have h1 : x^2≤1 := by nlinarith [sq_abs x,abs_nonneg x]
  have k := abs_le.mp hx
  have l := mul_le_mul_of_nonneg_left hl (show 0≤1-x by linarith)
  have r := mul_le_mul_of_nonneg_left hr (show 0≤1+x by linarith)
  unfold quad at l r ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha]

end
end ChainCert
