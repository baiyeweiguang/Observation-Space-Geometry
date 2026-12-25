import Coupled.Core

/-! Arithmetic in the many-view counterexample. The probability theorem
supplies the input masses for the last inequalities. -/
noncomputable section
namespace Coupled
open Finset

theorem tilted_value {d : ℝ} (hd : 0 < d) (x : ℝ) :
    (x^2+d^2)/(3*d/5)^2 - 1 = x^2/d^2 + 16/9*(1+x^2/d^2) := by
  field_simp
  ring

theorem anchor_floor {v z u w : ℝ} (hv : 1 ≤ v) (hz : 3/5 ≤ z)
    (hu : v-2/100000 ≤ u) (hw : 0 < w) (hw' : w ≤ z+2/100000) :
    (1-12/100000)*(v/z)^2 ≤ (u/w)^2 := by
  have hv0 : 0 < v := by linarith
  have hz0 : 0 < z := by linarith
  have hv1 : (1-2/100000)*v ≤ u := by linarith
  have hz1 : w ≤ (1+4/100000)*z := by linarith
  have h1 : ((1-2/100000)/(1+4/100000))*(v/z) ≤ u/w := by
    rw [le_div_iff₀ hw, ← mul_div_assoc, div_mul_eq_mul_div,div_le_iff₀ hz0]
    linarith only [mul_le_mul_of_nonneg_right hv1 hz0.le,
      mul_le_mul_of_nonneg_left hz1 hv0.le]
  have h2 : 0 ≤ ((1-2/100000)/(1+4/100000))*(v/z) := by
    apply mul_nonneg (by norm_num) (by positivity)
  have h3 : (1-12/100000:ℝ) ≤ ((1-2/100000)/(1+4/100000))^2 := by norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v/z))
  rw [← mul_pow] at h4
  exact h4.trans (by nlinarith)

theorem energy_budget {F n B : ℝ} (hn : 0 ≤ n) (hB : B ≤ 4*n)
    (h : F+n ≤ 25/9*(B+n)) : F+n ≤ 14*n := by linarith

theorem column_margin {F G M N k n m l h : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hk' : k ≤ 2*n) (he : n = 2*m)
    (hh : m/4 ≤ h) (hl : h/2 ≤ l) (hgap : G-F = 16/9*l)
    (ht : G+n ≤ 14*n) (hg : G-12/100000*(G+n) ≤ N) (hf : M ≤ F) :
    1/20 ≤ N/k-M/k := by
  rw [← sub_div,le_div_iff₀ hk]
  linarith

theorem winning_cell {A p q F G : ℝ} (hg : 1/20 ≤ G-F)
    (hw : A+p ≤ F+1/100) (hu : G-1/100 ≤ A+q) : p < q := by linarith

theorem cell_convex {a b x y t : ℝ} (h : a < b) (g : x < y)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    t*a+(1-t)*x < t*b+(1-t)*y := by
  rcases eq_or_lt_of_le ht with e|e
  · rw [← e]
    linarith
  linarith [mul_lt_mul_of_pos_left h e,
    mul_le_mul_of_nonneg_left g.le (sub_nonneg.mpr hu)]

theorem cone_jacobian {r a b : ℝ} (hr : 0 < r)
    (ha : r/16 ≤ a) (hb : 1/4 ≤ b) :
    r/2048 ≤ b*(a^2/(2*r)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*r)]
  have hs : (r/16)^2 ≤ a^2 := by nlinarith
  linarith only [hs,mul_le_mul_of_nonneg_right hb (sq_nonneg a)]

theorem gaussian_power {p q f : ℝ} (hp : 0 ≤ p) (hf : p ≤ f)
    (hs : f^2*p^6 ≤ q) : p^8 ≤ q := by
  have h : p^2 ≤ f^2 := by nlinarith
  linarith only [hs,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ p^6)]

theorem scale_eighth {x : ℝ} : x ≤ 1+x^8 := by
  rcases le_total x 1 with h|h
  · linarith [show 0 ≤ x^8 by positivity]
  have h2 : x ≤ x^2 := by nlinarith
  have h4 : x^2 ≤ x^4 := by nlinarith [sq_nonneg (x^2-1)]
  nlinarith [sq_nonneg (x^4-1)]

theorem cell_total {I : Type*} [Fintype I] (p : I → ℝ) (T : ℝ)
    (hm : ∑ i, (p i)^8 ≤ 1) (hT : T^8 = Fintype.card I) :
    T*(∑ i, p i) ≤ 2*T^8 := by
  have h := sum_le_sum (s := univ) (fun i _ => scale_eighth (x := T*p i))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    mul_pow,← mul_sum] at h
  linarith only [hT,h,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ T^8 from by positivity)]

/-- The axial component of the tilted direction identifies the label. -/
theorem tilt_indicator (s : ℝ) : 5/4*(4/5*s) = s := by ring

/-- With the common norm fixed, normalized coordinates give a cubic. -/
theorem cubic_entry {S : ℝ} (hS : S ≠ 0) (d x b : ℝ) :
    S^2*(x/S)^2/d^2+16/9*(5/4*(4/5*b))*(1+S^2*(x/S)^2/d^2) =
    x^2/d^2+16/9*b*(1+x^2/d^2) := by
  have h : S^2*(x/S)^2 = x^2 := by field_simp
  rw [h,tilt_indicator]

theorem cubic_accuracy {n k F m : ℝ} (hk : 0 < k) (hn : n ≤ k)
    (hF : F+n ≤ 14*n) (hu : m ≤ F) (hl : F-12/100000*(F+n) ≤ m) :
    0 ≤ F/k-m/k ∧ F/k-m/k ≤ 168/100000 := by
  rw [← sub_div]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hu) hk.le
  rw [div_le_iff₀ hk]
  linarith

theorem radial_average {L h n : ℝ} (hn : 0 < n) (ha : L/2 ≤ n*h) :
    L/(2*n) ≤ h := by
  rw [div_le_iff₀ (by positivity : 0 < 2*n)]
  linarith

end Coupled
