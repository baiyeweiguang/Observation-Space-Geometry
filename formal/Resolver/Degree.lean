import Resolver.Core

namespace Resolver
theorem prime47 : Nat.Prime 47 := by decide
set_option maxRecDepth 8000 in
theorem prime457 : Nat.Prime 457 := by decide

theorem tower_limit (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a ∧ a < 47) :
    ¬ 47 ∣ xs.prod := by
  induction xs with
  | nil => norm_num
  | cons a l ih =>
    intro hu
    rw [List.prod_cons] at hu
    rcases prime47.dvd_mul.mp hu with h1 | h2
    · have e := h a (by simp)
      exact (not_le.mpr e.2) (Nat.le_of_dvd e.1 h1)
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) h2

theorem prime_extension_factor {k : ℕ} (h : k ∣ 47) (hne : k ≠ 1) :
    k = 47 := (prime47.eq_one_or_self_of_dvd k h).resolve_left hne

theorem prime_factor_test {d : ℕ} (h : d ∣ 47) (h1 : 1 < d) (h2 : d < 47) :
    False := by
  have ht := prime_extension_factor h (by omega)
  omega

theorem affine_pair {K : Type*} [Field K] {a b x y : K} (hne : x ≠ y)
    (hx : a*x+b=x) (hy : a*y+b=y) : a=1 ∧ b=0 := by
  have e : (a-1)*(x-y)=0 := by linear_combination hx-hy
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne))
  rw [ha,one_mul] at hx
  exact ⟨ha,add_left_cancel (hx.trans (add_zero x).symm)⟩

theorem affine_excluded {K : Type*} [Field K] {a b x y z : K} (hne : x ≠ y)
    (hx : a*x+b=x) (hy : a*y+b=y) (hz : a*z+b ≠ z) : False := by
  have h := affine_pair hne hx hy
  exact hz (by rw [h.1,h.2,one_mul,add_zero])

theorem orbit_commutation {X : Type*} (s g : X → X) (x : X)
    (covers : ∀ y, ∃ n : ℕ, s^[n] x = y)
    (comm : ∀ z, g (s z) = s (g z)) (fix : g x = x) : ∀ y, g y = y := by
  intro y
  obtain ⟨n,rfl⟩ := covers y
  induction n with
  | zero => exact fix
  | succ n ih =>
    rw [Function.iterate_succ_apply',comm,ih]

theorem conjugation_pattern : 2 ≤ (7:ℕ) ∧ 7 < (47:ℕ) ∧ 47-7=(2:ℕ)*20 := by decide
end Resolver
