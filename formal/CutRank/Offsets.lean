import CutRank.Rank
namespace CutRank
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

theorem sat_pos (x a P A L : ℝ) (hx : x≤a)
    (ha : 0≤A) (hp : 2*A*a+L≤P) :
    L*|x-a| - A*x^2 + P*x ≤ -A*a^2+P*a := by
  rw [abs_of_nonpos (by linarith : x-a≤0)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx),
    show 0≤A*(a-x)^2 by positivity]

theorem sat_neg (x a P A L : ℝ) (hl : -a≤x)
    (ha : 0≤A) (hp : 2*A*a+L≤P) :
    L*|x-(-a)| - A*x^2 - P*x ≤ -A*(-a)^2-P*(-a) := by
  have hh := sat_pos (-x) a P A L (by linarith) ha hp
  rw [show -x-a=-(x-(-a)) by ring,abs_neg] at hh
  linarith

theorem sat_box (x v p A L : I → ℝ) (f g : ℝ)
    (h : f-g ≤ ∑ i,L i*|x i-v i|)
    (hs : ∀ i,L i*|x i-v i|-A i*(x i)^2-p i*x i≤ -A i*(v i)^2-p i*v i) :
    f - ∑ i,(A i*(x i)^2+p i*x i) ≤ g - ∑ i,(A i*(v i)^2+p i*v i) := by
  have ht : (∑ i, L i*|x i-v i|) ≤ (∑ i, (A i*(x i)^2+p i*x i)) -
      (∑ i, (A i*(v i)^2+p i*v i)) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith [hs i]
  linarith

theorem contact_sum (a b c x y : ℝ) (ha : x≤a) (hb : y≤b) (hc : a+b≤c)
    (he : c≤x+y) : c=a+b := by linarith

theorem union_bound (m D h n E : ℝ) (hm : 2*D*(D+1)*m≥h*n/3)
    (he : E≤D*n/2) (hh : 0<h) (hd : 0<D) :
    h*E≤3*D^2*(D+1)*m := by
  linarith [mul_le_mul_of_nonneg_left he hh.le,
    mul_le_mul_of_nonneg_left hm hd.le]

theorem normalized_gap {m D h E e a δ : ℝ} (hE : 0<E) (hd : 0<D)
    (hh : 0<h) (ha : 0<a) (hc : h*E≤3*D^2*(D+1)*m)
    (hs : m/4<δ) (he : e≤a*h/(48*D^2*(D+1))) :
    2*e<a/E*δ := by
  have ht : 0<48*D^2*(D+1) := by positivity
  rw [div_mul_eq_mul_div,lt_div_iff₀ hE]
  apply lt_of_mul_lt_mul_right _ ht.le
  have k := (le_div_iff₀ ht).mp he
  have hm : 0<m := pos_of_mul_pos_right ((mul_pos hh hE).trans_le hc)
    (by positivity : 0≤3*D^2*(D+1))
  linarith [mul_le_mul_of_nonneg_right k hE.le,
    mul_le_mul_of_nonneg_left hc ha.le, mul_lt_mul_of_pos_left hs (mul_pos ha ht),
    show 0<a*h*E by positivity, mul_pos hm (mul_pos ha ht)]

end
end CutRank
