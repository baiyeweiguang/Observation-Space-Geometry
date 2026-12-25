import Circuit.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorial.Basic

namespace Circuit
def deg (n : ℕ) := 3 * 5^n - 4^n

theorem pole_accounting (n : ℕ) :
    2 * 5^n + (5^n - 4^n) = deg n := by
  have := Nat.pow_le_pow_left (show 4 ≤ 5 by decide) n
  unfold deg
  omega

theorem deg_gt_one (n : ℕ) : 1 < deg n := by
  rw [← pole_accounting]
  have : 0 < 5^n := pow_pos (by decide) _
  omega

theorem cast_deg (n p : ℕ) :
    (deg n : ZMod p) = 3 * (5:ZMod p)^n - (4:ZMod p)^n := by
  have := Nat.pow_le_pow_left (show 4 ≤ 5 by decide) n
  unfold deg
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem power_factorial {a p b : ℕ} (hp : p.Prime) (hb : p ≤ b) (ha : ¬p ∣ a) :
    (a : ZMod p) ^ b.factorial = 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let u := ZMod.unitOfCoprime a (hp.coprime_iff_not_dvd.mpr ha).symm
  have hcard : Nat.card (ZMod p)ˣ ≤ p := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective (fun v : (ZMod p)ˣ => v.val)
      Units.val_injective).trans (ZMod.card p).le
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (orderOf_pos u)
    (orderOf_le_card.trans (hcard.trans hb))
  have e : u^b.factorial = 1 := by rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]
  change (u.val)^b.factorial = 1
  rw [← Units.val_pow_eq_pow_val,e,Units.val_one]

theorem avoids_small {p b : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    ¬p ∣ deg b.factorial := by
  intro h
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [cast_deg] at z
  have hn := Nat.factorial_pos b
  by_cases h5 : p ∣ 5
  · have he := ((Nat.dvd_prime Nat.prime_five).mp h5).resolve_left hp.ne_one
    subst p
    have h4 := power_factorial hp hb (show ¬5 ∣ 4 by decide)
    norm_num at h4
    rw [h4, show (5:ZMod 5) = 0 by decide,zero_pow hn.ne'] at z
    simp at z
    exact (by decide : (1:ZMod 5) ≠ 0) z
  have a := power_factorial hp hb h5
  norm_num at a
  rw [a] at z
  by_cases h4 : p ∣ 4
  · have hd : p ∣ 2^2 := h4
    have he := ((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    subst p
    rw [show (4:ZMod 2) = 0 by decide,zero_pow hn.ne'] at z
    exact (by decide : (3:ZMod 2)*1-0 ≠ 0) z
  have c := power_factorial hp hb h4
  norm_num at c
  rw [c] at z
  have ht : (↑(2:ℕ):ZMod p)=0 := by push_cast; linear_combination z
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp ht
  exact h4 (dvd_trans hd (show 2 ∣ 4 by decide))

theorem large_prime (b : ℕ) : ∃ p, p.Prime ∧ p ∣ deg b.factorial ∧ b < p := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (deg_gt_one b.factorial).ne'
  exact ⟨p,hp,hd,lt_of_not_ge fun h => avoids_small hp h hd⟩

end Circuit
