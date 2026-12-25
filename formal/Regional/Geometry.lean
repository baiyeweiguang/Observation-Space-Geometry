import Regional.Core

/-! Axial family and geometry estimates for the finite pose summary. -/
noncomputable section
namespace Regional
open Finset

theorem line_component (u s r a : ℝ) :
    (u-s*r+s*a)^2 = u^2-2*u*(r-a)*s+(r-a)^2*s^2 := by ring

theorem centered_array {I : Type*} [Fintype I] (s : I → ℝ)
    (hs : ∑ i, s i = 0) (u r a : ℝ) :
    (∑ i, (u-s i*r+s i*a)^2) =
       (∑ _i : I, u^2) + (r-a)^2 * ∑ i, (s i)^2 := by
  simp_rw [line_component]
  rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum,hs,mul_zero,sub_zero]

def centerV (p d b c : ℝ) := (p*d^2*b+d*c)/(1+p*d^2)
def vertLoss (p d b c v : ℝ) := p*(v-b)^2 + (v/d-c)^2

theorem vertical_square (p d b c v : ℝ) (hp : 0 < p) (hd : 0 < d) :
    vertLoss p d b c v = p*(b-d*c)^2/(1+p*d^2) +
       (p+1/d^2)*(v-centerV p d b c)^2 := by
  unfold vertLoss centerV
  have h : 0 < 1+p*d^2 := by positivity
  field_simp
  ring

theorem vertical_value (p d b c : ℝ) (hp : 0 < p) (hd : 0 < d) :
    (⨅ v : ℝ, vertLoss p d b c v) = p*(b-d*c)^2/(1+p*d^2) := by
  have hn : NN (vertLoss p d b c) := by intro v; unfold vertLoss; positivity
  apply le_antisymm
  · apply (trial hn (centerV p d b c)).trans
    rw [vertical_square p d b c _ hp hd, sub_self]
    simp
  apply le_ciInf
  intro v
  rw [vertical_square p d b c _ hp hd]
  exact le_add_of_nonneg_right (by positivity)

theorem axial_value (p t t₀ r a b : ℝ) (hp : 0 < p)
    (hd : 0 < 1-t*r) (ha : 0 < 1-t₀*a) :
    (⨅ v : ℝ, vertLoss p (1-t*r) b (b/(1-t₀*a)) v) =
      b^2 * (p*(t*r-t₀*a)^2 / ((1-t₀*a)^2*(1+p*(1-t*r)^2))) := by
  rw [vertical_value _ _ _ _ hp hd]
  have h : 0 < 1+p*(1-t*r)^2 := by positivity
  field_simp
  ring

theorem axial_pin {A r a lam z w : ℝ} (h : A*(r-a)^2+lam*z ≤ A*(a-a)^2+lam*w)
    (hl : 0 ≤ lam) (hz : 0 ≤ z) : A*(r-a)^2 ≤ lam*w := by
  rw [sub_self] at h
  linarith only [h,mul_nonneg hl hz]

theorem axial_slope {A r a lam z w : ℝ} (ha : 0 ≤ A) (hl : 0 < lam)
    (h : A*(r-a)^2+lam*z ≤ lam*w) :
    z ≤ (A*(r-a)^2+lam*z)/lam ∧ (A*(r-a)^2+lam*z)/lam ≤ w := by
  constructor
  · rw [le_div_iff₀ hl]
    nlinarith only [mul_nonneg ha (sq_nonneg (r-a))]
  rw [div_le_iff₀ hl, mul_comm w lam]
  exact h

theorem axial_clear (p a t t₀ : ℝ) (hp : 0 < p) :
    (p*(t*a-t₀*a)^2/((1-t₀*a)^2*(1+p*(1-t*a)^2))) * (1+p*(1-t*a)^2)
    = p*a^2/(1-t₀*a)^2*(t-t₀)^2 := by
  have h : 0 < 1+p*(1-t*a)^2 := by positivity
  field_simp

theorem anchor_margin {δ L t z : ℝ} (hd : 0 < δ) (hl : 0 < L)
    (ha : 1-t ≤ L*z) (hb : t*δ/2 ≤ L*z) :
    δ/((δ+2)*L) ≤ z := by
  rw [div_le_iff₀ (by positivity : 0 < (δ+2)*L)]
  linarith only [mul_le_mul_of_nonneg_left ha hd.le,hb]

theorem safe_depth {η z z' h Z : ℝ}
    (hz : η ≤ z) (hc : z-z' ≤ Z*h) (hs : Z*h ≤ η/2) : η/2 ≤ z' := by linarith

theorem ratio_change {x x' z z' : ℝ} (hz : 0 < z) (hz' : 0 < z') :
    x'/z'-x/z = ((x'-x) - (x/z)*(z'-z))/z' := by field_simp; ring

theorem margin_to_cost {M L Z h η : ℝ} (hm : 0 ≤ M)
    (hl : M ≤ L) (he : 0 < η) (hg : η/2 ≤ Z*h) :
    M ≤ 2*L*Z*h/η := by
  rw [le_div_iff₀ he]
  nlinarith only [mul_le_mul_of_nonneg_left hg (hm.trans hl),
    mul_le_mul_of_nonneg_right hl he.le]

end Regional
