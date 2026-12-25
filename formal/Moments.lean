import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Moments
noncomputable section

def kernel (s : ℝ) := 1 - 2*s + 3*s^2
def budget (t : ℝ) := t^3 * (4 + 3*t)

theorem relative (s : ℝ) :
    (1+s)^2 * kernel s = 1 + s^3 * (4 + 3*s) := by unfold kernel; ring

theorem kernelPositive (s : ℝ) : 0 < kernel s := by
  unfold kernel
  nlinarith [sq_nonneg (3*s-1)]

theorem momentBound {s t : ℝ} (ht : 0 ≤ t) (hl : -t ≤ s) (hh : s ≤ t) :
    |(1+s)^2 * kernel s - 1| ≤ budget t := by
  rw [relative, add_sub_cancel_left, abs_mul, abs_pow]
  have h : |s| ≤ t := abs_le.mpr ⟨hl,hh⟩
  have h2 : |4+3*s| ≤ 4+3*t := abs_le.mpr ⟨by linarith,by linarith⟩
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 3) h2 (abs_nonneg _) (by positivity)

theorem factor {a n s : ℝ} (ha : a ≠ 0) (hs : 1+s ≠ 0) :
    n^2 / a^2 * kernel s = (n/(a*(1+s)))^2 * ((1+s)^2 * kernel s) := by
  field_simp

theorem sumBound {ι : Type} (I : Finset ι) (f s : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hh : ∀ i ∈ I, |s i| ≤ t) (hf : ∀ i ∈ I, 0 ≤ f i) :
    |(∑ i ∈ I, f i * ((1+s i)^2 * kernel (s i))) - ∑ i ∈ I, f i| ≤
      (∑ i ∈ I, f i) * budget t := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have h := abs_le.mp (hh i hi)
  rw [← mul_sub_one, abs_mul, abs_of_nonneg (hf i hi)]
  exact mul_le_mul_of_nonneg_left (momentBound ht h.1 h.2) (hf i hi)

theorem cubicContract (a s n : ℝ) (ha : a ≠ 0) :
    n^2/a^2 * kernel (s/a) = (n^2*a^2 - 2*a*(n^2*s) + 3*(n^2*s^2))/a^4 := by
  unfold kernel
  field_simp

theorem channel (r d y : ℝ) :
    (r-y*d)^2 = r^2 - 2*r*d*y + d^2*y^2 := by ring

theorem shift (a b n : ℝ) :
    n^2*(a-b)^2=n^2*a^2-2*b*(n^2*a)+b^2*n^2 := by ring

theorem stepRatio {f g a b e : ℝ} (he : e < 1)
    (h : (1-e)*f ≤ a) (k : b ≤ (1+e)*g) (w : a ≤ b) :
    f ≤ (1+e)*g/(1-e) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-e)).2
  nlinarith

theorem bernsteinCenter {x a t : ℝ} (h : |x-a| ≤ t*a) :
    (1-t)*a ≤ x ∧ x ≤ (1+t)*a := by
  obtain ⟨hl,hh⟩ := abs_le.mp h
  constructor <;> nlinarith

theorem hull {ι : Type} (I : Finset ι) (p q b : ι → ℝ) {m : ℝ}
    (hb : ∀ i ∈ I, 0 ≤ b i) (h : ∀ i ∈ I, m*q i ≤ p i) :
    m*(∑ i ∈ I, b i*q i) ≤ ∑ i ∈ I, b i*p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (hb i hi)

theorem recurrence {p f a tail : ℝ} (ha : a ≠ 0) (h : p = a*f + tail) :
    f=(p-tail)/a := by rw [h,add_sub_cancel_right];field_simp

theorem quotient1 {d y d1 f f1 : ℝ} (hd : d ≠ 0) (h : y=d*f1+d1*f) :
    f1=(y-d1*f)/d := recurrence hd h

theorem quotient2 {d y d1 d2 f f1 f2 : ℝ} (hd : d ≠ 0)
    (h : y=d*f2+2*d1*f1+d2*f) : f2=(y-2*d1*f1-d2*f)/d := by
  field_simp
  linarith

theorem twoNodes {m0 m1 u v l h : ℝ} (he : h ≠ l)
    (ha : m0=u+v) (hb : m1=l*u+h*v) :
    u=(h*m0-m1)/(h-l) ∧ v=(m1-l*m0)/(h-l) := by
  have hn : h-l ≠ 0 := sub_ne_zero.mpr he
  rw [ha,hb]
  constructor <;> field_simp <;> ring

theorem variance {x l h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    x^2 ≤ (l+h)*x-l*h := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

theorem sameFour (a b c d e : ℝ) :
    let p := fun x : ℝ => a+b*x+c*x^2+d*x^3+e*x^4
    p 1 + 10*p 3 + 5*p 5 = 5*p 2 + 10*p 4 + p 6 := by dsimp;ring

def slope (s : ℝ) := s*((1-s/20)⁻¹-251/200)/(1-s/20)^2
theorem opposite :
    slope 1+10*slope 3+5*slope 5 < 0 ∧ 0 < 5*slope 2+10*slope 4+slope 6 := by
  norm_num [slope]

theorem fifth :
    (1:ℝ)^5 + 10*3^5+5*5^5 ≠ 5*2^5+10*4^5+6^5 := by norm_num

def hermite (b v x : ℝ) :=
  1/b^2 - 2*(x-b)/b^3 + (2*v+b)*(x-b)^2/(v^2*b^3)

theorem radau {x b v : ℝ} (hx : 0 < x) (hb : 0 < b) (hv : 0 < v) :
    1/x^2 - hermite b v x =
    (x-b)^2*(v-x)*(2*v*x+b*(v+x))/(x^2*v^2*b^3) := by
  unfold hermite
  field_simp
  ring

theorem radauLow {x b v : ℝ} (hx : 0 < x) (hb : 0 < b) (hv : 0 < v) (hk : x ≤ v) :
    hermite b v x ≤ 1/x^2 := by
  apply sub_nonneg.mp
  rw [radau hx hb hv]
  have h : 0 ≤ v-x := sub_nonneg.mpr hk
  positivity

theorem radauHigh {x b v : ℝ} (hx : 0 < x) (hb : 0 < b) (hv : 0 < v) (hk : v ≤ x) :
    1/x^2 ≤ hermite b v x := by
  apply sub_nonpos.mp
  rw [radau hx hb hv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hk))
      (by positivity)) (by positivity)

theorem atomMean {m v a : ℝ} (hd : a ≠ 0) (hp : v+a^2 ≠ 0) :
    v/(v+a^2)*(m-a) + a^2/(v+a^2)*(m+v/a) = m := by
  field_simp
  ring

theorem atomVar {v a : ℝ} (hd : a ≠ 0) (hp : v+a^2 ≠ 0) :
    v/(v+a^2)*a^2 + a^2/(v+a^2)*(v/a)^2 = v := by
  field_simp
  ring

theorem groupRatio {l h a x τ : ℝ} (ha : 0 < a) (hm : 2*a = l+h)
    (hx : l ≤ x) (hy : x ≤ h) (hb : h-l ≤ τ*(h+l)) :
    |x/a-1| ≤ τ := by
  rw [div_sub_one (ne_of_gt ha), abs_div, abs_of_pos ha]
  apply (div_le_iff₀ ha).2
  rw [abs_le]
  constructor <;> nlinarith

theorem lowerCubic {s : ℝ} (h : -1 < s) : (1+s)^2*(1-2*s) ≤ 1 := by
  have e : (1+s)^2*(1-2*s) = 1-s^2*(3+2*s) := by ring
  rw [e]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (by linarith))

theorem positiveQuartic (s : ℝ) :
    kernel s = ((3*s-1)^2+2)/3 := by unfold kernel;ring

theorem summedPacket {ι : Type} (I : Finset ι) (x d : ι → ℝ) (a : ℝ) (ha : a ≠ 0) :
    (∑ i ∈ I, (x i)^2/a^2 * kernel (d i/a)) =
      ((∑ i ∈ I, (x i)^2)*a^2 -2*a*(∑ i ∈ I, (x i)^2*d i)
        +3*(∑ i ∈ I, (x i)^2*(d i)^2))/a^4 := by
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, div_eq_mul_inv _ (a^4), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← div_eq_mul_inv]
  exact cubicContract a (d i) (x i) ha

-- A triangular coefficient system, with the nonzero pivot split out.
def coeff (q f : ℕ → ℝ) (n : ℕ) :=
  q 0 * f n + ∑ i ∈ Finset.range n, q (n-i)*f i

theorem recover (p q f : ℕ → ℝ) (hq : q 0 ≠ 0)
    (h : ∀ n, p n = coeff q f n) (n : ℕ) :
    f n = (p n - ∑ i ∈ Finset.range n, q (n-i)*f i) / q 0 :=
  recurrence hq (h n)

theorem uniqueSeries {p q f g : ℕ → ℝ} (hq : q 0 ≠ 0)
    (hf : ∀ n, p n = coeff q f n) (hg : ∀ n, p n = coeff q g n) : f=g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : (∑ i ∈ Finset.range n, q (n-i)*f i) = ∑ i ∈ Finset.range n, q (n-i)*g i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    rw [recover p q f hq hf n, recover p q g hq hg n, e]

end
end Moments
