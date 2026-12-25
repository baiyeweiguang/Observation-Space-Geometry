import Decision.Choice
namespace Decision
noncomputable section

def tilt (s t : ℝ) := 2*(s-t)^2/(3+s^2)

theorem stereo_square (s t r : ℝ) :
    2*(r-1)^2+2/3*(s*r-t)^2=tilt s t+
      2/3*(3+s^2)*(r-(3+s*t)/(3+s^2))^2 := by
  unfold tilt
  field_simp
  ring

theorem depth_positive (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    0<(3+s*t)/(3+s^2) := by positivity

theorem outside_cost (s w : ℝ) (hs : 1/4≤s) (hw : 1≤w) :
    1/32 < w*tilt s 0 := by
  have h : 2/49≤tilt s 0 := by
    unfold tilt
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem gate_cut {s w A B h : ℝ} (hw : 1≤w) (ha : w*tilt s 0≤A)
    (hb : B-h≤1/32) (hwin : A+h≤B) : s<1/4 := by
  by_contra! he
  linarith [outside_cost s w he hw]

theorem switch_rays (z a s u : ℝ) :
    (a*(1+z)+u-s)-(a+2)*z=u-(s-a+2*z) ∧
    (a*(1+z)+u-(s-1)/2)-(a+1)*(z+1/2)=u-(s-a+2*z)/2 := by
  constructor <;> ring

theorem cauchy3 (a b c u v w : ℝ) :
    (a*u+b*v+c*w)^2 ≤ (a^2+b^2+c^2)*(u^2+v^2+w^2) := by
  nlinarith [sq_nonneg (a*v-b*u),sq_nonneg (a*w-c*u),sq_nonneg (b*w-c*v)]

theorem switch_gap (q z : ℝ) (hz : 0<z) (hq : 0≤q) (hu : q≤1/2) :
    (2+6*z+14*z^2)*(2*q^2) < (2*(q+2*z))^2 := by
  have ha : 0≤16*q-12*q^2 := by nlinarith
  have hb : 0<16-28*q^2 := by nlinarith
  linarith [mul_nonneg hz.le ha,mul_pos (pow_pos hz 2) hb]

theorem switch_lower (q z u x y v : ℝ) (hz : 0<z) (hq : 0≤q) (hu : q≤1/2)
    (h0 : (1+z)*x=u) (h1 : z*y=u-(q+2*z))
    (h2 : (z+1/2)*v=u-(q+2*z)/2) :
    2*q^2 < x^2+y^2+v^2 := by
  have he : (1+z)*x+(-3*z)*y+(1+2*z)*v=2*(q+2*z) := by linarith
  have h := cauchy3 (1+z) (-3*z) (1+2*z) x y v
  rw [he,show (1+z)^2+(-3*z)^2+(1+2*z)^2=2+6*z+14*z^2 by ring] at h
  exact lt_of_mul_lt_mul_left ((switch_gap q z hz hq hu).trans_le h) (by positivity)

theorem switch_witness (q : ℝ) (hq : q<0) :
    ∃ z : ℝ, 0<z ∧ q+2*z=0 := ⟨-q/2,by linarith,by ring⟩

theorem identify_weight {s t a b g : ℝ} (hs : 0<s)
    (ha : 3*a*s+g*(s-t)*(3+s*t)=0) (hb : 3*b*s+g*(s-t)*(3+s*t)=0) :
    a=b := by
  apply mul_right_cancel₀ hs.ne'
  linarith

end
end Decision
