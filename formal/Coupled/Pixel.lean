import Coupled.Core

/-! A capped observation, its quadratic upper supports, and exact contact. -/
noncomputable section
namespace Coupled

def loss (M u v x y z : ℝ) : ℝ :=
  if 0 < z then min M (sq2 (x/z-u) (y/z-v)) else M

def size (M p q r s : ℝ) : ℝ :=
  1+p^2+q^2+sq2 r s+M

def quad (M p q r s a b t : ℝ) : ℝ :=
  sq2 r s + 2*(r*(a-p*t)+s*(b-q*t)) + 8*size M p q r s*sq3 a b t

theorem loss_ceiling (M u v x y z : ℝ) : loss M u v x y z ≤ M := by
  unfold loss
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem loss_scale {z : ℝ} (hz : 0 < z) (M u v x y t : ℝ) :
    loss M u v (x/z) (y/z) (t/z) = loss M u v x y t := by
  have h : 0 < t/z ↔ 0 < t := by
    rw [lt_div_iff₀ hz, zero_mul]
  unfold loss
  rw [if_congr h]
  · rw [div_div_div_cancel_right₀ hz.ne', div_div_div_cancel_right₀ hz.ne']
  · rfl

theorem near_fraction {t D G H : ℝ}
    (ht : 1/2 ≤ 1+t) (hh : 0 ≤ H)
    (hb : D ≤ H) (hg : -2*t*G ≤ H) :
    2*G/(1+t)+D/(1+t)^2 ≤ 2*G+8*H := by
  have ht0 : 0 < 1+t := by linarith
  have h1 : -2*t*G/(1+t) ≤ 2*H := by
    rw [div_le_iff₀ ht0]
    linarith [mul_le_mul_of_nonneg_right ht hh]
  have h2 : D/(1+t)^2 ≤ 4*H := by
    rw [div_le_iff₀ (sq_pos_of_pos ht0)]
    have ht2 : 1/4 ≤ (1+t)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ht2 hh]
  have h3 : 2*G/(1+t) = 2*G+(-2*t*G)/(1+t) := by
    field_simp
    ring
  linarith

theorem near_loss {M p q r s a b t : ℝ}
    (ht : 1/2 ≤ 1+t) (hM : 0 ≤ M) :
    loss M (p-r) (q-s) (p+a) (q+b) (1+t) ≤ quad M p q r s a b t := by
  have ht0 : 0 < 1+t := by linarith
  unfold loss
  rw [if_pos ht0]
  apply le_trans (min_le_right _ _)
  rw [perspective_change ht0, perspective_change (a := b) (p := q) ht0]
  let x := a-p*t
  let y := b-q*t
  let H := size M p q r s * sq3 a b t
  have he : sq2 (p+x/(1+t)-(p-r)) (q+y/(1+t)-(q-s)) =
      sq2 r s+2*(r*x+s*y)/(1+t)+sq2 x y/(1+t)^2 := by
    unfold sq2
    field_simp
    ring
  rw [he]
  have ht1 : sq2 x y + sq2 r s * t^2 ≤ H := by
    have hr : 0 ≤ sq2 r s := by unfold sq2; positivity
    change sq2 (a-p*t) (b-q*t) + sq2 r s*t^2 ≤ size M p q r s * sq3 a b t
    unfold size
    have hm : 0 ≤ sq3 a b t := by unfold sq3; positivity
    have hw : t^2 ≤ sq3 a b t := by unfold sq3; nlinarith [sq_nonneg a,sq_nonneg b]
    linarith only [transverse a b t p q, mul_nonneg hM hm,
      mul_le_mul_of_nonneg_left hw hr]
  have hb : sq2 x y ≤ H := by
    have h : 0 ≤ sq2 r s * t^2 := by unfold sq2; positivity
    linarith
  have hd : 0 ≤ sq2 x y := by unfold sq2; positivity
  have h := near_fraction ht (hd.trans hb) hb ((scaled_dot r s x y t).trans ht1)
  change _ ≤ sq2 r s+2*(r*x+s*y)+8*size M p q r s*sq3 a b t
  unfold H at h
  linarith only [h]

theorem far_loss {M p q r s a b t : ℝ} (ht : 1+t ≤ 1/2) (hM : 0 ≤ M) :
    M ≤ quad M p q r s a b t := by
  have hw : 1/4 ≤ sq3 a b t := by
    unfold sq3
    nlinarith [sq_nonneg a,sq_nonneg b]
  have hn : 0 ≤ sq3 a b t := by linarith
  have hr : 0 ≤ sq2 r s := by unfold sq2; positivity
  have hz : 0 ≤ 1+p^2+q^2 := by positivity
  unfold quad size
  linarith only [dot_lower r s (a-p*t) (b-q*t), transverse a b t p q,
    mul_nonneg hr hn, mul_nonneg hz hn, mul_le_mul_of_nonneg_left hw hM, hM]

theorem pixel_major {M : ℝ} (hM : 0 ≤ M) (p q r s a b t : ℝ) :
    loss M (p-r) (q-s) (p+a) (q+b) (1+t) ≤ quad M p q r s a b t := by
  rcases le_total (1/2) (1+t) with h|h
  · exact near_loss h hM
  exact (loss_ceiling _ _ _ _ _ _).trans (far_loss h hM)

def support (M u v p q d x y z : ℝ) :=
  quad M p q (p-u) (q-v) (x/d-p) (y/d-q) (z/d-1)

theorem support_upper {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (u v p q x y z : ℝ) :
    loss M u v x y z ≤ support M u v p q d x y z := by
  have h := pixel_major hM p q (p-u) (q-v) (x/d-p) (y/d-q) (z/d-1)
  rw [sub_sub_cancel,sub_sub_cancel,add_sub_cancel,add_sub_cancel,add_sub_cancel,
    loss_scale hd] at h
  exact h

theorem support_contact {z : ℝ} (hz : 0 < z) (M u v x y : ℝ) :
    support M u v (x/z) (y/z) z x y z = sq2 (x/z-u) (y/z-v) := by
  unfold support quad
  rw [div_self hz.ne']
  unfold sq3
  ring

theorem pixel_attained (M : ℝ) (u v x y z : ℝ) :
    loss M u v x y z = M ∨
    ∃ p q d : ℝ, 0 < d ∧ loss M u v x y z = support M u v p q d x y z := by
  by_cases hz : 0 < z
  · by_cases h : M ≤ sq2 (x/z-u) (y/z-v)
    · left; rw [loss,if_pos hz,min_eq_left h]
    right
    exact ⟨x/z, y/z, z, hz, by rw [support_contact hz,loss,if_pos hz,
      min_eq_right (le_of_not_ge h)]⟩
  left
  rw [loss,if_neg hz]

end Coupled
