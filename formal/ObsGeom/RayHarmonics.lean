import ObsGeom.RayScale

noncomputable section
namespace ObsGeom
open Finset

/-- Positive tail after the odd mode 2k+1, with the common factor 1/π removed. -/
def rhTail (k : ℕ) : ℝ := 1/((2*(k:ℝ)+1)*(2*(k:ℝ)+3))

def rhWeight (k : ℕ) : ℝ := 4/((2*(k:ℝ)+3)*((2*(k:ℝ)+3)^2-4))

theorem rh_step (k : ℕ) : rhTail k - rhTail (k+1) = rhWeight k := by
  unfold rhTail rhWeight
  push_cast
  have h : (2*(k:ℝ)+3)^2-4 = (2*(k:ℝ)+1)*(2*(k:ℝ)+5) := by ring
  rw [h]
  field_simp
  ring

theorem rh_pos (k : ℕ) : 0 ≤ rhWeight k := by
  unfold rhWeight
  rw [show (2*(k:ℝ)+3)^2-4 = (2*(k:ℝ)+1)*(2*(k:ℝ)+5) by ring]
  positivity

theorem rh_telescopes (k n : ℕ) :
    ∑ j ∈ range n, rhWeight (k+j) = rhTail k - rhTail (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ← rh_step, ← Nat.add_assoc]
    ring

theorem rh_remainder (k n : ℕ) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    |∑ j ∈ range n, rhWeight (k+j)*u j| ≤ rhTail k := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h : ∑ j ∈ range n, |rhWeight (k+j)*u j| ≤ ∑ j ∈ range n, rhWeight (k+j) := by
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (rh_pos _)]
    exact mul_le_of_le_one_right (rh_pos _) (hu _)
  apply h.trans
  rw [rh_telescopes]
  exact sub_le_self _ (by unfold rhTail; positivity)

theorem rh_kernel {A C x B : ℝ} (ha : 0 < A) (hp : 0 < x)
    (hh : x^2=A*C) :
    rsVal A B C = C*(1-(max (B/x) 0)^2) := by
  unfold rsVal
  have hx : max (B/x) 0 = max B 0 / x := by
    rcases le_total 0 B with e|e
    · rw [max_eq_left e,max_eq_left (div_nonneg e hp.le)]
    · rw [max_eq_right e,max_eq_right (div_nonpos_of_nonpos_of_nonneg e hp.le),zero_div]
  rw [hx,div_pow,hh]
  have hc' : C ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    exact (pow_pos hp 2).ne' hh
  field_simp

theorem rh_scale_error {C K P E : ℝ} (hc : 0 ≤ C) (he : |K-P| ≤ E) :
    |C*(1-K) - C*(1-P)| ≤ C*E := by
  rw [show C*(1-K) - C*(1-P) = C*(P-K) by ring,abs_mul,
      abs_of_nonneg hc,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left he hc

end ObsGeom
