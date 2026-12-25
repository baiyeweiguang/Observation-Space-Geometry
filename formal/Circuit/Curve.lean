import Circuit.Core
namespace Circuit
noncomputable section
def hpReal (v : ℝ) := (1-6*v^2)/(4*(1+2*v^2)^3)
def bp (s : ℝ) := 3072*(-4+20*s-4*s^2)/(10-4*s)^2
def bpp (s : ℝ) := 516096/(10-4*s)^3

theorem stationarity (v x : ℝ) :
    1+v-v/(4*(1+2*v^2)^2) = x ↔ 4*(1+v-x)*(1+2*v^2)^2-v = 0 := by
  have h : 0 < 4*(1+2*v^2)^2 := by positivity
  rw [sub_eq_iff_eq_add',eq_comm,← eq_sub_iff_add_eq,div_eq_iff h.ne']
  constructor <;> intro he <;> linarith

theorem real_contraction (v : ℝ) : |hpReal v| ≤ 1/4 := by
  rw [hpReal,abs_div,abs_of_pos (show (0:ℝ)<4*(1+2*v^2)^3 by positivity),
      div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg v,show 0≤v^4 by positivity, show 0≤v^6 by positivity]

theorem real_interval {v l s : ℝ} (hv : 0≤v) (hl : l≤8) (hs : s≤1/4)
    (ha : 1/6≤s) (he : 1+v-v/(4*(1+2*v^2)^2) = l*s) : v≤4/3 := by
  have h : v/(4*(1+2*v^2)^2) ≤ v/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show 0≤v^3 by positivity,show 0≤v^5 by positivity]
  nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ s by linarith)]

theorem stabilizer_bounds (s : ℝ) (ha : 1/6 ≤ s) (hb : s ≤ 1/4) :
    516 ≤ bpp s ∧ bpp s ≤ 800 := by
  have hl : 9 ≤ 10-4*s := by linarith
  have hu : 10-4*s ≤ 10 := by linarith
  have ht : 0 < (10-4*s)^3 := pow_pos (by linarith) 3
  rw [bpp,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> linarith [pow_le_pow_left₀ (by linarith) hl 3,
    pow_le_pow_left₀ (by linarith) hu 3]

theorem pair_bounds (s l v : ℝ) (ha : 1/6 ≤ s) (hb : s ≤ 1/4)
    (hl : 7 ≤ l) (hu : l≤8) :
    400 ≤ bpp s - l^2/(1-hpReal v) ∧ bpp s - l^2/(1-hpReal v) ≤ 800 := by
  have hc := abs_le.mp (real_contraction v)
  have hd : 0 < 1-hpReal v := by linarith
  have he : l^2/(1-hpReal v) ≤ 100 := by
    rw [div_le_iff₀ hd]; nlinarith
  have hf := stabilizer_bounds s ha hb
  have hg : 0 ≤ l^2/(1-hpReal v) := by positivity
  constructor <;> linarith

theorem brackets (l v t : ℝ) (hl : 7≤l) (hu : l≤8) (hv : 0≤v) (hw : v≤4/3)
    (ht : |t| ≤ 1/16) : bp (1/6)-l*(1+v)<t ∧ t<bp (1/4)-l*(1+v) := by
  have := abs_le.mp ht
  unfold bp
  norm_num
  constructor <;> nlinarith

end
end Circuit
