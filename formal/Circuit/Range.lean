import Circuit.Core
namespace Circuit
noncomputable section

theorem positive_ray {u d l z : ℝ} (hd : 0<d) (hl : 0<l)
    (ha : 1-u ≤ l*z) (hb : u*d/2 ≤ l*z) :
    d/((d+2)*l) ≤ z := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ha hd.le]

theorem transported {eta z z' D h : ℝ} (hz : eta≤z)
    (hc : |z'-z|≤D*h) (hh : D*h≤eta/2) : eta/2≤z' := by
  linarith [abs_le.mp hc]

theorem first_pixel {a b D u z w : ℝ} (hz : 0<z)
    (ha : |a|≤D) (hb : |b|≤D) (hu : |u|≤w) :
    |(a-u*b)/z| ≤ (1+w)*D/z := by
  rw [abs_div,abs_of_pos hz]
  apply div_le_div_of_nonneg_right _ hz.le
  calc
    _ ≤ |a|+|u*b| := abs_sub _ _
    _ ≤ D+w*D := by
      rw [abs_mul]
      exact add_le_add ha (mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu))
    _ = _ := by ring

theorem second_pixel {a b D u z w c r P L : ℝ} (hz : 0<z)
    (ha : |a|≤D) (hb : |b|≤D) (hu : |u|≤w) (hc : |c|≤L) (hr : |r|≤P) :
    |(a-u*b-2*c*r)/z| ≤ ((1+w)*D+2*L*P)/z := by
  rw [abs_div,abs_of_pos hz]
  apply div_le_div_of_nonneg_right _ hz.le
  have he : |a-u*b| ≤ (1+w)*D := by
    simpa using first_pixel (z:=1) (by norm_num) ha hb hu
  apply (abs_sub _ _).trans
  refine add_le_add he ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hr (abs_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans hc))

theorem dual_support {F : ℝ → ℝ} (x C g : ℝ)
    (h : ∀ y, F y ≤ F x + g*(y-x)+C*(y-x)^2) (y : ℝ) :
    F y - C*y^2 - (g-2*C*x)*y ≤ F x - C*x^2 - (g-2*C*x)*x := by
  linarith [h y]

theorem tilt_bound {x g C L : ℝ} (hc : 0≤C) (hx : |x|≤1) (hg : |g|≤L) :
    |g-2*C*x| ≤ L+2*C := by
  refine (abs_sub _ _).trans (add_le_add hg ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*C)]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0≤2*C)).trans (mul_one _).le

theorem lift_ceiling {x g L M C r : ℝ} (hg : |g|≤L) (hr : 0<r)
    (hm : 0≤M) (hd : r≤|x|) (hc : M+L*r ≤ C*r^2) (hl : 0≤L) :
    M ≤ g*x+C*x^2 := by
  have hc' : 0 ≤ C := nonneg_of_mul_nonneg_left (by nlinarith : 0≤C*r^2) (by positivity)
  have he : L ≤ C*r := by
    apply le_of_mul_le_mul_right _ hr
    nlinarith
  have hf := mul_le_mul_of_nonneg_right hg (abs_nonneg x)
  rw [← abs_mul] at hf
  have hw := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
  have hx : 0 ≤ C*(|x|-r)^2 := by positivity
  nlinarith [neg_le_abs (g*x),sq_abs x,congrArg (fun z => C*z) (sq_abs x)]


theorem ray_round {t a b c u v r : ℝ} (ht : 0≤t ∧ t≤1) (hr : 0≤r)
    (ha : |a|≤u*r) (hb : |b|≤v) (hc : |c|≤r) :
    |(1-t)*a+c*b| ≤ (u+v)*r := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1-t)]
  have h1 : (1-t)*|a|≤|a| := by nlinarith [abs_nonneg a]
  have h2 := mul_le_mul hc hb (abs_nonneg _) hr
  linarith

theorem trial_increase (e m u : ℝ) (hu : 0≤u ∧ u≤1)
    (he : (2*m+1)*u≤e/2) : (m+u)^2≤m^2+e/2 := by
  nlinarith

theorem grid_offset_majorant (F y v c w e : ℝ)
    (h : F ≤ y + w*e/2) (hg : y≤v) (hv : v+w*e/2≤c) :
    F ≤ c := by linarith

theorem grid_offset_slack (A y v c w e : ℝ)
    (h : y≤A) (hg : v≤y+w*e/2) (hv : c=v+w*e/2) :
    c ≤ A+w*e := by linarith

end
end Circuit
