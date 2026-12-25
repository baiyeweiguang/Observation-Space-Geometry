import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Stream
noncomputable section

-- Finite differences of one numerator and one positive depth.
theorem ray (n d u v : ℝ) (hd : d ≠ 0) (hs : d+v ≠ 0) :
    ((n+u)/(d+v)-n/d)*(1+v/d)=(d*u-n*v)/d^2 := by
  field_simp
  ring

theorem gauge (j c l : ℝ) (hc : 1+c ≠ 0) (hl : 1+l ≠ 0) :
    j/(1+c) * (1+(c-l)/(1+l)) = j/(1+l) := by
  field_simp
  ring

theorem reverseGauge (l : ℝ) (hl : 1+l ≠ 0) : 1-l/(1+l) = 1/(1+l) := by
  field_simp
  ring

theorem positiveAverage {ι : Type} (I : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    {m : ℝ} (hp : 0 < m) (h : ∀ i ∈ I, m ≤ 1+c i) :
    0 < 1+ ∑ i ∈ I, w i*c i := by
  have k := Finset.sum_le_sum (s:=I) (fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at k
  exact hp.trans_le k

theorem exactExpansion {ι : Type} (I : Finset ι) (r v j c : ι → ℝ)
    (hv : ∀ i ∈ I, v i * (1 + c i) = j i) :
    (∑ i ∈ I, (r i + v i)^2) - (∑ i ∈ I, (r i)^2) =
      2*(∑ i ∈ I, r i*j i) + (∑ i ∈ I, (v i)^2) -
      2*(∑ i ∈ I, r i*c i*v i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hv i hi]
  ring

-- t = norm of the original linear response and z = norm of the exact change.
theorem control {t z ν R : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ ν)
    (h : t ≤ z + ν*t*z) (hz : z ≤ 2*R) :
    (1-2*(ν*R))*t ≤ z := by
  nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg hn ht)]

theorem radius {t z γ R : ℝ} (h : (1-2*γ)*t ≤ z) (hz : z ≤ 2*R)
    (hg : γ < 1/2) : t ≤ 2*R/(1-2*γ) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-2*γ)).2
  rw [mul_comm]
  exact h.trans hz

def margin (g : ℝ) := (1-2*g)*(1-4*g)

theorem marginPositive {g : ℝ} (h : g < 1/4) : 0 < margin g := by
  unfold margin
  exact mul_pos (by linarith) (by linarith)

theorem curvature {t z γ : ℝ} (ht : 0 ≤ t) (h : (1-2*γ)*t ≤ z) (hg : γ < 1/4) :
    margin γ*t^2 ≤ z^2 - 2*γ*t*z := by
  have h₁ : 0 ≤ z-(1-2*γ)*t := sub_nonneg.mpr h
  have h₂ : 0 ≤ z+(1-4*γ)*t := by
    have h₃ := mul_nonneg (by linarith : 0 ≤ 1-2*γ) ht
    exact add_nonneg (h₃.trans h) (mul_nonneg (by linarith) ht)
  unfold margin
  nlinarith [mul_nonneg h₁ h₂]

theorem lowerModel {F F' g t z e ν R : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ ν)
    (h : t ≤ z + ν*t*z) (hz : z ≤ 2*R) (hg : ν*R < 1/4)
    (he : e ≤ ν*R*t*z) (hf : F'-F=2*g+z^2-2*e) :
    2*g+margin (ν*R)*t^2 ≤ F'-F := by
  linarith [curvature ht (control ht hn h hz) hg]

theorem globalGap {F F' g t lam b : ℝ} (hp : 0 < lam)
    (h : 2*g+lam*t^2 ≤ F'-F) (hc : -b*t ≤ g) :
    F-F' ≤ b^2/lam := by
  apply (le_div_iff₀ hp).2
  nlinarith [sq_nonneg (lam*t-b),mul_le_mul_of_nonneg_right h hp.le,
    mul_le_mul_of_nonneg_right hc hp.le]

theorem pointGap {F F' g t z e ν R b : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ ν)
    (h : t ≤ z + ν*t*z) (hz : z ≤ 2*R) (hg : ν*R < 1/4)
    (he : e ≤ ν*R*t*z) (hf : F'-F=2*g+z^2-2*e) (hc : -b*t ≤ g) :
    F-F' ≤ b^2/margin (ν*R) :=
  globalGap (marginPositive hg) (lowerModel ht hn h hz hg he hf) hc

theorem stationary {F F' t lam : ℝ} (hp : 0 < lam)
    (h : 2*0+lam*t^2 ≤ F'-F) : F ≤ F' := by
  linarith [mul_nonneg hp.le (sq_nonneg t)]

-- Halfspace correction to the unconstrained quadratic gain.
theorem cap {a t s u lam : ℝ} (ha : 0 < a) (hp : 0 < lam)
    (hs : lam*s ≤ u) (ht : t ≤ s) :
    (2*u*t-lam*t^2)/a ≤ (2*u*s-lam*s^2)/a := by
  apply div_le_div_of_nonneg_right _ ha.le
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs),
             mul_nonneg hp.le (sq_nonneg (s-t))]

theorem compare {d a b c : ℝ} (h : a ≤ b) (k : c ≤ d) (w : d < a) : c < b :=
  lt_of_le_of_lt k (w.trans_le h)

theorem aggregate {ι : Type} (I : Finset ι) (a b e : ι → ℝ)
    (h : ∀ i ∈ I, a i - b i ≤ e i) :
    (∑ i ∈ I, a i) - (∑ i ∈ I, b i) ≤ ∑ i ∈ I, e i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum h

theorem profileOrder {ι : Type} (I : Finset ι) (a b f g e : ι → ℝ)
    (h : ∀ i ∈ I, a i - f i ≤ e i) (k : ∀ i ∈ I, g i ≤ b i)
    (w : (∑ i ∈ I, b i) < (∑ i ∈ I, a i)-(∑ i ∈ I, e i)) :
    (∑ i ∈ I, g i) < ∑ i ∈ I, f i := by
  linarith [aggregate I a f e h, Finset.sum_le_sum k]

theorem derivativeChannel (D n u v : ℝ) (h : D ≠ 0) :
    (u * D - n*v)/(D^2) = (u-(n/D)*v)/D := by
  field_simp

theorem repeatUnique {d q : ℝ} (hd : 0 ≤ d) (hq : q < 1)
    (h : d ≤ q*d) : d=0 := by nlinarith

theorem repeatBound (z : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, z (i+1) ≤ q*z i) (n : ℕ) : z n ≤ q^n*z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact (h n).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by ring))

-- Residual-energy comparison in a stale normal metric.
theorem defectGain {t r x c : ℝ} (hc : 0 < c) (h : 2*r*x-c*x^2 ≥ t) :
    t ≤ r^2/c := by
  apply (le_div_iff₀ hc).2
  nlinarith [sq_nonneg (r-c*x),mul_le_mul_of_nonneg_right h hc.le]

theorem affineCase {u v : ℝ} (h : v*(1+0)=u) : v=u := by simpa using h

-- A residual channel of a rotated projection. e and k are numerator
-- coefficients of degrees two and three after subtracting the predicted ray.
theorem cubicRemainder {j e k d b v : ℝ} (h : v*(1+d+b) = j+e+k) :
    v-j-(e-d*j)=k-b*j-(d+b)*(v-j) := by linarith

theorem signedLower {F F' t g z q r k a s : ℝ}
    (h : F'-F=2*g+z^2+2*q+2*r) (hz : k^2*t^2 ≤ z^2)
    (hq : a*t^2 ≤ q) (hr : -s*t^2 ≤ r) :
    2*g+(k^2+2*a-2*s)*t^2 ≤ F'-F := by linarith

theorem boundary {F F' t b c g : ℝ} (ht : 0 < t)
    (h : 2*g+c*t^2 ≤ F'-F) (hg : -b*t ≤ g)
    (hc : 2*b < c*t) : F < F' := by
  nlinarith [mul_lt_mul_of_pos_right hc ht]

theorem selfMap {a b t R q : ℝ} (hq : 0 ≤ q) (ht : t ≤ R)
    (h : a ≤ q*t+b) (hc : q*R+b ≤ R) : a ≤ R := by
  linarith [mul_le_mul_of_nonneg_left ht hq]

theorem dotLDL {d b c u v w a f g : ℝ}
    (ha : d*a=u) (hf : d*f=v-b*a) (hg : d*g=w-b*f-c*a) :
    d*(u*g+v*f+w*a) + b*(u*f+v*a) + c*(u*a) = 2*u*w+v^2 := by
  linear_combination w*ha + v*hf + u*hg

theorem logPivot {d b c : ℝ} (hd : d ≠ 0) :
    (b/d)^2-2*c/d = (b^2-2*c*d)/d^2 := by field_simp

theorem squaredSum {ι : Type} (I : Finset ι) (e : ι → ℝ) {j : ι} (h : j ∈ I) :
    (e j)^2 ≤ ∑ i ∈ I, (e i)^2 := by
  exact Finset.single_le_sum (f := fun i => (e i)^2) (fun i _ => sq_nonneg _) h

end
end Stream
