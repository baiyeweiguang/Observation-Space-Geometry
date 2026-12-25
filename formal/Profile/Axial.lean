import Profile.Core

/-! An axial example for the full profile at nonzero transverse offset. -/
noncomputable section
namespace Profile

theorem vertical_square (b c v d p : ℝ) (hd : 0 < d) (hp : 0 < p) :
    p*(v-b)^2 + (v/d-c)^2 =
      p*(b-d*c)^2/(1+p*d^2)+(p+1/d^2)*(v-(p*d^2*b+d*c)/(1+p*d^2))^2 := by
  have h : 0 < 1+p*d^2 := by positivity
  field_simp
  ring

theorem axial_gap {h u l : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ l)
    (hmax : l ≤ 1/128) (h0 : 2*u^2+l*h ≤ l*(2/9)) : |u| < 1/32 := by
  have he : 2*u^2 ≤ 1/128*(2/9) := by nlinarith [mul_nonneg hl hh]
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

theorem center_gap {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    57/32 ≤ 1+2*(1-3/16*a)^2 ∧ |1-3/16*a| ≤ 13/16 := by
  exact ⟨by nlinarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem response_poles {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    57/256 ≤ (1/a-3/16)^2+1/(2*a^2) := by
  have h : 1/2 ≤ 1/a := by
    field_simp
    linarith
  have h' : 1/8 ≤ 1/(2*a^2) := by
    field_simp
    nlinarith
  nlinarith

theorem axial_numbers :
    let r : ℝ := 1/32
    let t : ℝ := 5/16
    let v := 1/4+t*r
    let z := 3/8+t*r
    let d := 4*(13/16+v)*t
    let b := 4*t^2
    1/2 < 57/32-4*(13/16)*v-2*v^2 ∧
    32/9*z^2*2 < 11/10 ∧
    32/9*(4*z*t+4*z^2*d) < 5 ∧
    32/9*(4*t^2+16*z*t*d+z^2*(16*d^2+4*b)) < 27 ∧
    5/512+(27/512)*r < r ∧ 2*r^2+(11/10)/128 < 11/1000 := by
  norm_num

end Profile
