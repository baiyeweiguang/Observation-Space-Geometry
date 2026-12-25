import Observable.Access
import Mathlib.Analysis.Normed.Group.Basic
namespace Observable
noncomputable section
variable {X Y : Type*} [SeminormedAddCommGroup Y]

theorem three_norm (a b c : Y) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a-b) (b-c)

theorem discarded_bound (f g : X → Y) (x z : X) {R s h K : ℝ}
    (fitted : ∀ y, ‖f y-g y‖≤R*s+K*R^2/2) (same : ‖g x-g z‖≤h) :
    ‖f x-f z‖ ≤ 2*R*s+K*R^2+h := by
  have t := three_norm (f x) (g x) (f z)
  have u := three_norm (g x) (g z) (f z)
  rw [norm_sub_rev (g z)] at u
  linarith [fitted x,fitted z]

theorem antipodal_separation (f b : X → Y) (x z : X) {R s K : ℝ}
    (fit : ∀ y, ‖f y-b y‖≤K*R^2/2) (large : 2*R*s≤‖b x-b z‖) :
    2*R*s-K*R^2≤‖f x-f z‖ := by
  have t := three_norm (b x) (f x) (b z)
  have u := three_norm (f x) (f z) (b z)
  rw [norm_sub_rev (b x) (f x)] at t
  linarith [fit x,fit z]

theorem continuous_obstruction {A : Type*} (q : X → A) (f : X → Y)
    (d : X → X → ℝ) (R s K c e : ℝ) (hc : 0≤c)
    (hit : ∃ x z,q x=q z ∧ 2*R*s-K*R^2≤‖f x-f z‖)
    (low : ∀ x z,c*‖f x-f z‖≤d x z)
    (diam : ∀ x z,q x=q z → d x z≤e) : c*(2*R*s-K*R^2)≤e := by
  obtain ⟨x,z,h,t⟩ := hit
  exact (mul_le_mul_of_nonneg_left t hc).trans ((low x z).trans (diam x z h))

theorem scalar_diameter (a b c r : ℝ) (h : |a-c|≤r) (k : |b-c|≤r) :
    |a-b|≤2*r := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

theorem tail_energy {I : Type*} [Fintype I] (a s : I → ℝ) (t : ℝ)
    (h : ∀ i,(s i)^2≤t^2) :
    ∑ i,(s i*a i)^2≤t^2*∑ i,(a i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

end
end Observable
