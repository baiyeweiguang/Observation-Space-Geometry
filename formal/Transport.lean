import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Transport
noncomputable section

-- Correspondence, centering and the one-direction profile.
theorem pairedVertical (a b y : ℝ) :
    (a-y)^2 + (b-y)^2 = (a-b)^2/2 + 2*(y-(a+b)/2)^2 := by ring

theorem oppositeNoise (y h : ℝ) :
    ((y+h)-(y-h))^2 / 2 = 2*h^2 := by ring

theorem rankOne (t p m z : ℝ) :
    t - 2*p*z + m*z^2 = (t - p^2/m) + m*(z-p/m)^2 ∨ m = 0 := by
  by_cases h : m = 0
  · exact Or.inr h
  · left
    field_simp
    ring

theorem spectralProfile {ι : Type} (I : Finset ι) (t p z : ι → ℝ) :
    (∑ i ∈ I, t i) - (∑ i ∈ I, (p i)^2) ≤
      ∑ i ∈ I, (t i - 2*p i*z i + (z i)^2) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (p i-z i)]

theorem topDirection {t q q' r : ℝ} (h : q' ≤ q) (h' : t-q' ≤ r) :
    t-q ≤ r := by linarith

theorem baselineScale {v w : ℝ} (hv : v ≠ 0) : (w/v)*v = w := by field_simp

theorem forwardRay {u v t : ℝ} (h : 1-t*v ≠ 0) :
    u-(u-v)/(1-t*v) = v*(1-t*((u-v)/(1-t*v))) := by
  linear_combination -(div_mul_cancel₀ (u-v) h)

theorem forwardTail (s : ℝ) (n : ℕ) :
    (1-s)*(∑ k ∈ Finset.range n, s^k) = 1-s^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

-- Frozen moment equations and their transport.
theorem numerator (u v d m n : ℝ) :
    (u-m*d)^2 + (v-n*d)^2 =
    u^2+v^2-2*m*u*d-2*n*v*d+(m^2+n^2)*d^2 := by ring

theorem congruence {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (p : ι → κ → ℝ) (a b : κ → ℝ) :
    (∑ i ∈ I, w i * (∑ j ∈ J, a j * p i j) * (∑ l ∈ J, b l * p i l)) =
    ∑ j ∈ J, ∑ l ∈ J, a j*b l * ∑ i ∈ I, w i * p i j * p i l := by
  conv => rhs; rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalMinimum {ι : Type} (I : Finset ι) (r z : ι → ℝ)
    (h : (∑ i ∈ I, r i*z i) = 0) :
    (∑ i ∈ I, (r i)^2) ≤ ∑ i ∈ I, (r i + z i)^2 := by
  have m : (∑ i ∈ I, (r i + z i)^2) =
      (∑ i ∈ I, (r i)^2) + 2*(∑ i ∈ I, r i*z i) + ∑ i ∈ I, (z i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [m,h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem normalizedPush {d u v : ℝ} (h : d ≠ 0) :
    (u/d)^2*(v/d)^2 = u^2*v^2/d^4 := by field_simp

theorem frozenPullback {s f d : ℝ} (h : d ≠ 0) (h' : s ≠ 0) :
    (s/d)^2*(f/s)^2 = (f/d)^2 := by field_simp

theorem quadraticGuard {f s t : ℝ} (hf : 0 ≤ f) (ht : t < 1)
    (hs : -t ≤ s) (hu : s ≤ t) :
    f*(1-t)^2 ≤ f*(1+s)^2 ∧ f*(1+s)^2 ≤ f*(1+t)^2 := by
  constructor
  · apply mul_le_mul_of_nonneg_left _ hf
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · apply mul_le_mul_of_nonneg_left _ hf
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem quarticRemainder (s : ℝ) :
    (1+s)^2*(1-2*s+3*s^2) - 1 = (4+3*s)*s^3 := by ring

theorem homogeneousEquation {h b z d : ℝ} (hd : d ≠ 0)
    (hr : h*z + b*d = 0) : h*(z/d)+b = 0 := by
  field_simp
  linarith

-- Independent correction and its unnormalized second moment.
theorem correctedMoment {ι : Type} (I : Finset ι) (x y u v : ι → ℝ) :
    (∑ i ∈ I, (x i-u i)*(y i-v i)) =
      (∑ i ∈ I, x i*y i) - (∑ i ∈ I, x i*v i) -
      (∑ i ∈ I, u i*y i) + (∑ i ∈ I, u i*v i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem descentEstimate {q g b c α : ℝ} (h : b ≤ c*g) :
    q - 2*α*g + α^2*b ≤ q-α*(2-α*c)*g := by
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg α)]

theorem descent {q q' g c α : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ α)
    (hs : α*c ≤ 2) (h : q' ≤ q-α*(2-α*c)*g) : q' ≤ q := by
  have m := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hs)) hg
  linarith

-- A real-arithmetic certificate against an unrestricted comparison point.
theorem defectSquare {q a t p : ℝ} (h : -(a*t) ≤ p) :
    q - a^2 + (t-a)^2 ≤ q + 2*p + t^2 := by linarith

theorem comparisonSquare (b r v z : ℝ) :
    (b+z^2)*(r^2+v^2*b) - b*(r+v*z)^2 = (r*z-b*v)^2 := by ring

theorem lowerBound {f b r v z : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hz : r+v*z ≠ 0) (h : b+z^2 ≤ f*(r+v*z)^2) :
    b/(r^2+v^2*b) ≤ f := by
  have hp : 0 < r^2+v^2*b := by positivity
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  calc
    b*(r+v*z)^2 ≤ (b+z^2)*(r^2+v^2*b) := by
      linarith [comparisonSquare b r v z, sq_nonneg (r*z-b*v)]
    _ ≤ f*(r+v*z)^2*(r^2+v^2*b) := mul_le_mul_of_nonneg_right h hp.le
    _ = _ := by ring

theorem unrestricted {f q a t R v p : ℝ}
    (hb : a^2 ≤ q) (hr : 0 < R) (ha : 0 ≤ a) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hp : -(a*t) ≤ p) (h : q + 2*p + t^2 ≤ f*(R+v*t)^2) :
    (q-a^2)/((R+v*a)^2+v^2*(q-a^2)) ≤ f := by
  apply lowerBound (z:=t-a) (sub_nonneg.mpr hb) (by positivity)
  · have w : 0 < R+v*t := by positivity
    linarith
  · rw [show R+v*a+v*(t-a) = R+v*t by ring]
    exact (defectSquare hp).trans h

theorem ratioGap {l u opt f : ℝ}
    (h : l ≤ opt) (k : f ≤ u) : f-opt ≤ u-l := by linarith

theorem finiteUpper {ι : Type} (I : Finset ι) (f s : ι → ℝ) {R : ℝ}
    (hf : ∀ i ∈ I, 0 ≤ f i) (hs : ∀ i ∈ I, |s i| ≤ R) :
    (∑ i ∈ I, f i*(s i)^2) ≤ (∑ i ∈ I, f i)*R^2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hf i hi)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hs i hi) _

theorem finiteGuard {ι : Type} (I : Finset ι) (f s : ι → ℝ) {t : ℝ}
    (hf : ∀ i ∈ I, 0 ≤ f i) (ht : t < 1) (hs : ∀ i ∈ I, |s i| ≤ t) :
    (∑ i ∈ I, f i) ≤ (∑ i ∈ I, f i*(1+s i)^2)/(1-t)^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have v := abs_le.mp (hs i hi)
  exact (quadraticGuard (hf i hi) ht v.1 v.2).1

theorem fullComparison {ι : Type} (I : Finset ι) (f s : ι → ℝ) {q a t R v p : ℝ}
    (hf : ∀ i ∈ I, 0 ≤ f i) (hs : ∀ i ∈ I, |s i| ≤ R+v*t)
    (hb : a^2 ≤ q) (hr : 0 < R) (ha : 0 ≤ a) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hp : -(a*t) ≤ p) (hq : q + 2*p + t^2 = ∑ i ∈ I, f i*(s i)^2) :
    (q-a^2)/((R+v*a)^2+v^2*(q-a^2)) ≤ ∑ i ∈ I, f i := by
  apply unrestricted hb hr ha ht hv hp
  rw [hq]
  exact finiteUpper I f s hf hs

-- The two-view cost obstruction. z is squared vertical noise, l the smaller root.
theorem epipolarDet (a b h : ℝ) :
    (a^2+b^2)*h^2-(a*h)^2 = b^2*h^2 := by ring

theorem epipolarCorrection {A z l b : ℝ} (ha : 0 < A)
    (h : l*(A+z-l) = b^2*z) :
    z*b^2/A-l = l*(z-l)/A := by
  field_simp
  linarith

theorem epipolarBound {A z l b : ℝ} (ha : 0 < A) (hl : 0 ≤ l) (hu : l ≤ z)
    (h : l*(A+z-l) = b^2*z) :
    0 ≤ z*b^2/A-l ∧ z*b^2/A-l ≤ z^2/(4*A) := by
  rw [epipolarCorrection ha h]
  constructor
  · exact div_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) ha.le
  · field_simp
    nlinarith [sq_nonneg (z-2*l)]

theorem epipolarLocal {A z l b s : ℝ} (ha : 0 < A) (hl : 0 ≤ l)
    (h : l*(A+z-l) = b^2*z) (hs : z ≤ s*A) :
    z*b^2/A ≤ (1+s)*l := by
  have m := mul_le_mul_of_nonneg_right hs hl
  rw [div_le_iff₀ ha]
  nlinarith [sq_nonneg l]

-- A spectral interval gives a scalar contraction on each quadratic eigenspace.
theorem intervalContraction {l u x : ℝ}
    (hl : 0 < l) (hx : l ≤ x) (hy : x ≤ u) :
    |1-(2/(u+l))*x| ≤ (u-l)/(u+l) := by
  have h : 0 < u+l := by linarith
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem energySum {ι : Type} (I : Finset ι) (w a : ι → ℝ) {b : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, |a i| ≤ b) (n : ℕ) :
    (∑ i ∈ I, w i*(a i)^(2*n)) ≤ (∑ i ∈ I, w i)*b^(2*n) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  have h := pow_le_pow_left₀ (abs_nonneg (a i)) (ha i hi) (2*n)
  rw [pow_mul,sq_abs,← pow_mul] at h
  exact h

theorem momentError {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    (x+d)^2-x^2 = d*(2*x+d) ∧ 0 ≤ d*(2*x+d) := by
  constructor
  · ring
  · positivity

end
end Transport
