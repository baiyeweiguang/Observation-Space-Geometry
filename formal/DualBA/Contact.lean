import DualBA.Projection

namespace DualBA
noncomputable section
def width (a t : ℝ) := (a^2-1)*t^2/2
def error (a t p : ℝ) := (1+t^2)*p+a*t

theorem left_identity (a t p : ℝ) :
    (1+t^2)*(pair a 1 t - p - 1/2) = width a t - error a t p := by
  have hd := den_pos t
  unfold pair width error
  field_simp
  ring

theorem right_identity (a t p : ℝ) :
    (1+t^2)*(pair a (-1) t + p - 1/2) = width a t + error a t p := by
  have hd := den_pos t
  unfold pair width error
  field_simp
  ring

theorem contact_iff (a t p : ℝ) :
    (1/2 ≤ pair a 1 t - p ∧ 1/2 ≤ pair a (-1) t + p) ↔
      |error a t p| ≤ width a t := by
  have h := den_pos t
  have l := left_identity a t p
  have r := right_identity a t p
  rw [abs_le]
  constructor
  · rintro ⟨u,v⟩
    have a1 := mul_nonneg h.le (sub_nonneg.mpr u)
    have a2 := mul_nonneg h.le (sub_nonneg.mpr v)
    constructor <;> linarith
  · rintro ⟨u,v⟩
    constructor
    · apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (by linarith [l,v] : 0 ≤ (1+t^2)*(pair a 1 t-p-1/2)) h
    · apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (by linarith [r,u] : 0 ≤ (1+t^2)*(pair a (-1) t+p-1/2)) h

theorem flat_forced {t p : ℝ} (hl : 1/2 ≤ pair 1 1 t - p)
    (hr : 1/2 ≤ pair 1 (-1) t + p) : (1+t^2)*p = -t := by
  have h := (contact_iff 1 t p).mp ⟨hl,hr⟩
  unfold width error at h
  rw [abs_le] at h
  linarith

theorem rational_success {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    1/2 ≤ pair a 1 t - (-a*t/(1+t^2)) ∧ 1/2 ≤ pair a (-1) t + (-a*t/(1+t^2)) := by
  rw [contact_iff]
  have hd := den_pos t
  have he : error a t (-a*t/(1+t^2)) = 0 := by
    unfold error
    field_simp
    ring
  rw [he,abs_zero]
  have hc : 0 ≤ a^2-1 := by nlinarith
  exact div_nonneg (mul_nonneg hc (sq_nonneg _)) (by norm_num)

theorem reflect (a t : ℝ) : pair a 1 (-t) = pair a (-1) t := by
  unfold pair
  ring

theorem price_normalize {f g l r p : ℝ} (he : l+r = 1)
    (hl : l ≤ f-p) (hr : r ≤ g+p) :
    1/2 ≤ f-(p+l-1/2) ∧ 1/2 ≤ g+(p+l-1/2) := by
  constructor <;> linarith

theorem affine_criterion {a b : ℝ} (h : 1 ≤ a) (hb : 0 < b) :
    (∀ t : ℝ, |t| ≤ b → |error a t (-a*t)| ≤ width a t) ↔
    2*a*b ≤ a^2-1 := by
  have hid (t : ℝ) : |error a t (-a*t)| = a* |t| *t^2 := by
    unfold error
    rw [show (1+t^2)*(-a*t)+a*t = -(a*t)*t^2 by ring,
        abs_mul,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ a by linarith),abs_of_nonneg (sq_nonneg t)]
  constructor
  · intro e
    have k := e b (abs_of_pos hb).le
    rw [hid,abs_of_pos hb] at k
    unfold width at k
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hb.ne')
    linarith
  · intro e t ht
    rw [hid]
    unfold width
    have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ a by linarith)
    linarith [mul_le_mul_of_nonneg_right (show 2*(a* |t|) ≤ a^2-1 by linarith) (sq_nonneg t)]

end
end DualBA
