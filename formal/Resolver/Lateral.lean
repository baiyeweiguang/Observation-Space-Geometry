import Resolver.Core
namespace Resolver

theorem center3 (a b c m : ℝ) :
    (a-m)^2+(b-m)^2+(c-m)^2 =
    ((a-b)^2+(a-c)^2+(b-c)^2)/3+3*(m-(a+b+c)/3)^2 := by ring

theorem contrast (x y : ℝ) :
    x^2+y^2-(x+y)^2/3 = 2*(x^2+y^2-x*y)/3 := by ring

theorem centered_gram (x y z t : ℝ) :
    x^2+y^2+z^2+t^2-((x-z)^2+(y-t)^2)/3 =
    2*(x^2+z^2+x*z+y^2+t^2+y*t)/3 := by ring

theorem rayleigh_fit {g f c h : ℝ} (hg : 0 < g) :
    c - 2*f*h + g*h^2 = c-f^2/g + g*(h-f/g)^2 := by
  field_simp
  ring

theorem rayleigh_lower {g f c h : ℝ} (hg : 0 < g) :
    c-f^2/g ≤ c - 2*f*h + g*h^2 := by
  rw [rayleigh_fit hg]
  exact le_add_of_nonneg_right (by positivity)

theorem rayleigh_equality {g f c : ℝ} (hg : 0 < g) :
    c-2*f*(f/g)+g*(f/g)^2=c-f^2/g := by
  rw [rayleigh_fit hg]
  simp

theorem spectral_witness {g k c p M : ℝ} (hg : 0 < g)
    (h : k ≤ M*g) : c-M+p ≤ c-k/g+p := by
  linarith [(div_le_iff₀ hg).mpr h]

theorem priced_gap {g k c p v : ℝ} (hg : 0 < g) :
    v ≤ c-k/g+p ↔ 0 ≤ (c+p-v)*g-k := by
  rw [sub_nonneg, ← div_le_iff₀ hg]
  constructor <;> intro q <;> linarith

theorem sign_pair (f d : ℝ) : ((f+d)^2+(f-d)^2)/2=f^2+d^2 := by ring

theorem stationary_ratio (A B C D E F s : ℝ) :
    ((2*B+2*C*s)*(D+2*E*s+F*s^2)-(A+2*B*s+C*s^2)*(2*E+2*F*s))/2 =
     (B*D-A*E)+(C*D-A*F)*s+(C*E-B*F)*s^2 := by ring

end Resolver
