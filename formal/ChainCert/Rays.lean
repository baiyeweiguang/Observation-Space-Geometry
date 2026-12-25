import ChainCert.Core
namespace ChainCert
noncomputable section

theorem ratio_length {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0<b/a ∧ a*(b/a)=b := ⟨div_pos hb ha,by field_simp⟩

theorem chain_step {l s : ℝ} (hl : 0<l) (hs : 0<s) :
    0<l*s ∧ (l*s)/l=s := ⟨mul_pos hl hs,by field_simp⟩

theorem same_scale {r s x z : ℝ} (hr : 0<r) (hs : 0<s) :
    (r*x)/(r*s)=x/s ∧ (r*z)/(r*s)=z/s := by
  constructor <;> field_simp

theorem back_project {u X Z b h : ℝ}
    (hp : X+h=u*(Z+h*b)) (hd : 1-u*b≠0) :
    h=(u*Z-X)/(1-u*b) := by
  rw [eq_div_iff hd]
  linarith

theorem front_project {x X Z b k t : ℝ}
    (a : x-k=t*X) (c : 1-k*b=t*Z) (hd : Z-b*X≠0) :
    k=(x*Z-X)/(Z-b*X) := by
  rw [eq_div_iff hd]
  linear_combination -Z*a + X*c

theorem scale_unique {s t h k : ℝ}
    (hn : 0<h) (a : s*h=k) (b : t*h=k) : s=t :=
  mul_right_cancel₀ hn.ne' (a.trans b.symm)

theorem common_ratio_obstruction (s : ℝ) :
    (1:ℝ)/2 ≤ (s-1)^2+(s-2)^2 := by nlinarith [sq_nonneg (s-3/2)]

theorem positive_depth {d D e : ℝ} (h : |d-D|≤e) (g : e<D) : 0<d := by
  have w := (abs_le.mp h).1
  linarith

theorem pixel_screen {r a U t : ℝ} (ha : 0≤a) (hb : r^2+a≤U)
    (hu : U≤t^2) (ht : 0≤t) : |r|≤t := by
  nlinarith [sq_abs r,abs_nonneg r]

theorem projective_derivative (a b c d r : ℝ) :
    b*(c+d*r)-d*(a+b*r)=b*c-d*a := by ring

end
end ChainCert
