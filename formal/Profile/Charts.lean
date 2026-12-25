import Profile.Core

/-! Algebraic pieces of the anchor chart and exact rational certification. -/
noncomputable section
namespace Profile

theorem from_anchors {p q v : ℝ} (h : 0 < p-q) :
    let Z := 2/(p-q)
    let X := (p+q)*Z/2
    let Y := v*Z
    0 < Z ∧ (X+1)/Z = p ∧ Y/Z = v ∧ (X-1)/Z = q := by
  dsimp
  refine ⟨by positivity,?_,?_,?_⟩ <;> field_simp <;> ring

theorem anchor_solution {p q v X Y Z : ℝ} (hz : 0 < Z)
    (hp : (X+1)/Z = p) (hq : (X-1)/Z = q) (hv : Y/Z = v) :
    p-q = 2/Z ∧ X = (p+q)*Z/2 ∧ Y = v*Z := by
  rw [← hp,← hq,← hv]
  constructor
  · rw [← sub_div]
    ring
  constructor
  · field_simp
    ring
  · field_simp

theorem ratio_shift {p u v x y : ℝ} (hv : v ≠ 0) (hp : x=p*y) :
    u/v-p = (u-x-p*(v-y))/v := by
  rw [hp]
  field_simp
  ring

theorem guard_trap {t a d b s r : ℝ} (h : (1-d)*t ≤ 4*b*(1+s+(1+a)*t)+(1+s)*b)
    (hpos : 0 < 1-d-4*b*(1+a))
    (hs : 5*(1+s)*b < (1-d-4*b*(1+a))*r) : t < r := by
  apply lt_of_mul_lt_mul_left _ hpos.le
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem certificate_numbers :
    let x : ℝ := 1/160
    let E : ℝ := 1/2000
    let r : ℝ := 1/250
    let o : ℝ := 1/160000
    let c : ℝ := 1/40000
    let α := 4*o/(1-2*o)
    let s := c+α*(1+x+c)
    let d0 := x+s
    let d := d0+(1+α)*r
    let Y := (1+x)/(1-x)
    let R0 := E+(1+Y)*s/(1-d0)
    let dp := 2*d/(1-d)
    let j := ((2+dp)*α+dp+2*d)/(1-d)
    let b2 := 2*(1+α)*(2+j)/(1-d)
    let R := R0+(2+j)*r
    let q := 2*(2*j*(2+j)+j+2*R*b2)
    let a := 2*(1+2*j)*R0
    let δ := (1+Y+E)*α+Y-1+E
    let f := 1-δ-4*R0*(1+α)
    let ell := 2*(2*j*(2+j)+j)
    let ebar := R0+b2*r^2/2
    let proj := 1+(2+j)*(1+2*j)*2/(1-ell)
    let B := 2*ebar^2*proj
    ell < 1 ∧ B < 702/100000000 ∧ B/512 < 1372/100000000000 ∧
    2*o < 1 ∧ d < 1 ∧ q+a/r < 9/10 ∧ 0 < f ∧
    5*(1+d0)*R0 < 77/100 * f*r ∧ 2*R^2 < 155/1000000 ∧
    2*R^2 * (1/2)^9 < 301/1000000000 := by
  norm_num

end Profile
