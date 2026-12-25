import Regional.Core
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! The exact obstruction requires arbitrarily many independent responses.
The main lemma applies over any field, in particular to the complexification
of the real axial kernels. -/
noncomputable section
namespace Regional
open Polynomial Finset
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

def clearPoly (D : I → F[X]) (c : I → F) :=
  ∑ i, C (c i) * ∏ j ∈ univ.erase i, D j

theorem clear_eval (D : I → F[X]) (c : I → F) (x : F) :
    eval x (clearPoly D c) =
      ∑ i, c i * ∏ j ∈ univ.erase i, eval x (D j) := by
  unfold clearPoly
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_prod]

theorem clear_fraction (D : I → F[X]) (c : I → F) (x : F)
    (h : ∀ i, eval x (D i) ≠ 0) :
    eval x (clearPoly D c) =
      (∑ i, c i / eval x (D i)) * ∏ j, eval x (D j) := by
  rw [clear_eval,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase univ (fun j => eval x (D j)) hi]
  rw [← mul_assoc, div_mul_cancel₀ _ (h i)]

theorem at_pole (D : I → F[X]) (c : I → F) (x : F) (i : I)
    (hz : eval x (D i) = 0) :
    eval x (clearPoly D c) =
      c i * ∏ j ∈ univ.erase i, eval x (D j) := by
  rw [clear_eval]
  apply sum_eq_single i
  · intro j _ h
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ i⟩) hz, mul_zero]
  intro h
  exact False.elim (h (mem_univ i))

theorem pole_independence (D : I → F[X]) (c : I → F)
    (S : Set F) (hs : S.Infinite)
    (hregular : ∀ x ∈ S, ∀ i, eval x (D i) ≠ 0)
    (hzero : ∀ x ∈ S, (∑ i, c i / eval x (D i)) = 0)
    (hpoles : ∀ i, ∃ x, eval x (D i) = 0 ∧ ∀ j, j ≠ i → eval x (D j) ≠ 0) :
    ∀ i, c i = 0 := by
  have hp : clearPoly D c = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ hs
    intro x hx
    change eval x (clearPoly D c) = eval x 0
    rw [clear_fraction D c x (hregular x hx),hzero x hx,zero_mul,eval_zero]
  intro i
  obtain ⟨x,hz,hn⟩ := hpoles i
  have h := at_pole D c x i hz
  rw [hp,eval_zero] at h
  have hprod : (∏ j ∈ univ.erase i, eval x (D j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact hn j (mem_erase.mp hj).1
  exact (mul_eq_zero.mp h.symm).resolve_right hprod

theorem axial_nonzero (p a x : ℝ) (hp : 0 < p) :
    0 < 1+p*(1-a*x)^2 := by positivity

theorem axial_pole_parts {p a u v : ℝ} (hau : a*u = 1)
    (hv : p*(a*v)^2 = 1) :
    1+p*((1-a*u)^2-(a*v)^2) = 0 ∧ -2*p*(1-a*u)*a*v = 0 := by
  rw [hau]
  constructor <;> linarith only [hv]

theorem axial_pole_unique {p a b u v : ℝ} (hp : p ≠ 0) (hb : b ≠ 0)
    (hv : v ≠ 0) (hau : a*u=1) (him : -2*p*(1-b*u)*b*v=0) :
    b = a := by
  have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at hau; exact zero_ne_one hau
  have h : 1-b*u=0 := by
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num : (-2:ℝ) ≠ 0) hp) hn) hb) hv) him
  exact mul_right_cancel₀ hu (show b*u=a*u by linarith)

end Regional
