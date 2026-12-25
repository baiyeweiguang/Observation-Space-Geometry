import CutRank.Rank
namespace CutRank
noncomputable section

def scatter (x y : ℝ) := 2*(x^2+y^2-x*y)/3
def profile (b w : ℝ) := b*w/(b+w)
def edge (b x y : ℝ) := profile b (scatter x y)

theorem scatter_center (x y : ℝ) :
    (x-(x+y)/3)^2+(y-(x+y)/3)^2+((x+y)/3)^2=scatter x y := by
  unfold scatter
  ring

theorem scatter_nonneg (x y : ℝ) : 0≤scatter x y := by
  unfold scatter
  nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem scatter_le (x y : ℝ) (hx : |x|≤1/4) (hy : |y|≤1/4) :
    scatter x y ≤ 1/8 := by
  unfold scatter
  have := abs_le.mp hx
  have := abs_le.mp hy
  nlinarith [sq_nonneg (x+y),abs_le.mp hx]

theorem square_point (b w r : ℝ) (hb : 2≤b) (hw : 0≤w) :
    b*(1-r)^2+w*r^2 = profile b w+(b+w)*(r-b/(b+w))^2 := by
  have hn : 0<b+w := by linarith
  unfold profile
  field_simp
  ring

theorem point_minimum (b w r : ℝ) (hb : 2≤b) (hw : 0≤w) :
    0<b/(b+w) ∧ profile b w≤b*(1-r)^2+w*r^2 := by
  have hp : 0<b := by linarith
  refine ⟨by positivity,?_⟩
  rw [square_point b w r hb hw]
  exact le_add_of_nonneg_right (by positivity)

theorem profile_bounds {b w : ℝ} (hb : 2≤b) (hw : 0≤w) (ht : w≤1/8) :
    16/17*w≤profile b w ∧ profile b w≤w := by
  have h : 0<b+w := by linarith
  unfold profile
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb hw]

theorem edge_bounds (b x y : ℝ) (hb : 2≤b) (hx : |x|≤1/4) (hy : |y|≤1/4) :
    16/17*scatter x y≤edge b x y ∧ edge b x y≤scatter x y :=
  profile_bounds hb (scatter_nonneg x y) (scatter_le x y hx hy)

theorem edge_gap (b : ℝ) (hb : 2≤b) :
    edge b (1/4) (1/4)+1/16 < edge b (1/4) (-1/4) := by
  have h1 := (edge_bounds b (1/4) (1/4) hb (by norm_num) (by norm_num)).2
  have h2 := (edge_bounds b (1/4) (-1/4) hb (by norm_num) (by norm_num)).1
  unfold scatter at h1 h2
  linarith

theorem edge_symmetry (b x y : ℝ) :
    edge b x y=edge b (-x) (-y) ∧ edge b x y=edge b y x := by
  unfold edge scatter
  constructor <;> congr 1 <;> ring

theorem eliminate_opposite (b c h : ℝ) (hb : 2≤b) (hc : 2≤c) (hh : |h|≤1/4) :
    4/51≤edge b (1/4) h+edge c h (-1/4) := by
  have h1 := (edge_bounds b (1/4) h hb (by norm_num) hh).1
  have h2 := (edge_bounds c h (-1/4) hc hh (by norm_num)).1
  unfold scatter at h1 h2
  nlinarith [sq_nonneg h]

theorem eliminate_aligned (b c : ℝ) (hb : 2≤b) (hc : 2≤c) :
    edge b (1/4) (1/8)+edge c (1/8) (1/4) ≤ 1/16 := by
  have h1 := (edge_bounds b (1/4) (1/8) hb (by norm_num) (by norm_num)).2
  have h2 := (edge_bounds c (1/8) (1/4) hc (by norm_num) (by norm_num)).2
  unfold scatter at h1 h2
  linarith

theorem hidden_gap (a b : ℝ) (ha : a≤1/16) (hb : 4/51≤b) : a+1/64<b := by
  linarith

end
end CutRank
