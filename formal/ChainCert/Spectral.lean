import ChainCert.Core
namespace ChainCert
noncomputable section

def mode₂ (x : ℝ) := 2*x^2-1

theorem mode_bound {x : ℝ} (h : |x|≤1) : |mode₂ x|≤1 := by
  have a : x^2≤1 := by nlinarith [abs_nonneg x,sq_abs x]
  rw [abs_le,mode₂]
  constructor <;> nlinarith [sq_nonneg x]

theorem cheb (a b c x : ℝ) :
    a*x^2+2*b*x+c = (c+a/2)+2*b*x+(a/2)*mode₂ x := by
  unfold mode₂
  ring

theorem mode_product {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) : |x*y|≤1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x,abs_nonneg y]

theorem drop_mode {a v : ℝ} (b : ℝ) (h : |v|≤1) :
    b-|a|≤b+a*v ∧ b+a*v≤b+|a| := by
  have t : |a*v|≤|a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  constructor <;> linarith [(abs_le.mp t).1,(abs_le.mp t).2]

theorem mode_cost {x y a v w : ℝ} (h : |v|≤1) (h' : |w|≤1) (k : x≤y) :
    x+a*v-2*|a| ≤ y+a*w := by
  linarith [(drop_mode (a:=a) x h).2,(drop_mode (a:=a) y h').1]

theorem affine_failure (a : ℝ) :
    (1:ℝ) > ((1:ℝ)^2-1)^2-a*1 ∨ (1:ℝ) > ((-1:ℝ)^2-1)^2-a*(-1) := by
  by_cases h : 0≤a
  · left; linarith
  · right; linarith

theorem quadratic_rescue (x : ℝ) :
    1≤(x^2-1)^2+5/2*x^2 ∧ 0≤3*x^2-5/2*x^2 := by
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg (x^2)]

theorem telescope_curvature (a b p x y z : ℝ) :
    (a*x^2-p*y^2)+(p*y^2+b*z^2)=a*x^2+b*z^2 := by ring

theorem transferred_curvature {a b c p m : ℝ} (ha : m<a+p)
    (y x : ℝ) :
    (a+p)*x^2+2*b*x*y+c*y^2 - ((c-m)-b^2/(a+p-m))*y^2 =
    m*(x^2+y^2)+(a+p-m)*(x+b*y/(a+p-m))^2 := by
  have h : 0<a+p-m := by linarith
  field_simp
  ring

end
end ChainCert
