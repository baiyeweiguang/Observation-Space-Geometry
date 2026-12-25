import ObsGeom.SixRays
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Parity of a camera ring, its obstruction to bounded local predicates,
and the vanishing of the top Fourier coefficient of proper-subset sums. -/
noncomputable section
namespace ObsGeom
open Matrix Finset
variable {K T : Type*} [Fintype K] [DecidableEq K]
def bitSign (b : Bool) : ℝ := if b then -1 else 1
def handSign (s : K → Bool) : ℝ := ∏ i, bitSign (s i)
def flipAt (i : K) (s : K → Bool) := Function.update s i (!s i)

omit [Fintype K] in
theorem flip_away (i j : K) (s : K → Bool) (h : j ≠ i) :
    flipAt i s j = s j := by simp [flipAt,h]
omit [Fintype K] in
theorem flip_twice (i : K) (s : K → Bool) : flipAt i (flipAt i s) = s := by
  funext j; by_cases h : j=i
  · subst j; simp [flipAt]
  simp [flipAt,h]

theorem flip_sign (i : K) (s : K → Bool) : handSign (flipAt i s) = -handSign s := by
  unfold handSign
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => bitSign (s j)) (mem_univ i)]
  have hc := prod_congr (s₁:=univ.erase i) (s₂:=univ.erase i)
    (f:=fun j => bitSign (flipAt i s j)) (g:=fun j => bitSign (s j)) rfl
    (fun j hj => congrArg bitSign (flip_away i j s (mem_erase.mp hj).1))
  rw [hc]
  simp only [flipAt,Function.update_self]
  cases hs : s i <;> simp [bitSign]

theorem missing_link (P : (K → Bool) → Prop) (i : K)
    (localP : ∀ s, P (flipAt i s) → P s)
    (evenOK : ∀ s, handSign s = 1 → P s) (s : K → Bool) (odd : handSign s = -1) :
    P s := by
  exact localP s (evenOK _ (by rw [flip_sign,odd,neg_neg]))

theorem parity_cancel (f : (K → Bool) → ℝ) (i : K)
    (missing : ∀ s, f (flipAt i s) = f s) :
    ∑ s, handSign s * f s = 0 := by
  refine sum_involution (fun s _ => flipAt i s) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => flip_twice _ _)
  · intro s _; rw [flip_sign,missing]; ring
  · intro s _ _ h
    have e := congrFun h i
    simp [flipAt] at e

theorem proper_terms_cancel [Fintype T] (f : T → (K → Bool) → ℝ)
    (localF : ∀ t, ∃ i, ∀ s, f t (flipAt i s) = f t s) :
    ∑ s, handSign s * ∑ t, f t s = 0 := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  obtain ⟨i,hi⟩ := localF t
  exact parity_cancel _ i hi

theorem no_single_separator [Fintype T] (f : T → (K → Bool) → ℝ)
    (localF : ∀ t, ∃ i, ∀ s, f t (flipAt i s) = f t s)
    (weak : ∀ s, 0 ≤ handSign s * ∑ t, f t s) :
    ¬ ∃ s, 0 < handSign s * ∑ t, f t s := by
  rintro ⟨s,h⟩
  exact (ne_of_gt h) ((sum_eq_zero_iff_of_nonneg (fun x _ => weak x)).mp
    (proper_terms_cancel f localF) s (mem_univ s))

omit [DecidableEq K] in
theorem ring_telescope (next : K ≃ K) (a q : K → ℝ) (nz : ∀ i, a i ≠ 0)
    (edge : ∀ i, a (next i) = q i * a i) : ∏ i, q i = 1 := by
  have he := Fintype.prod_equiv next (fun i => q i * a i) a (fun i => (edge i).symm)
  rw [prod_mul_distrib] at he
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun i _ => nz i)) (he.trans (one_mul _).symm)

theorem nonzero_row {R : M3} (hr : Proper R) : ∃ j, R 0 j ≠ 0 := by
  by_contra! h
  have e := hr.2
  simp [det_fin_three,h] at e

omit [DecidableEq K] in
theorem ring_necessary (next : K ≃ K) (R : K → M3) (hr : ∀ i, Proper (R i))
    (s : K → Bool) (edge : ∀ i j, R (next i) 0 j = bitSign (s i) * R i 0 j)
    (i : K) (connected : ∀ l, ∃ n : ℕ, (⇑next)^[n] i = l) :
    handSign s = 1 := by
  obtain ⟨j,h⟩ := nonzero_row (hr i)
  have propagate (l : K) : R l 0 j ≠ 0 := by
    obtain ⟨n,rfl⟩ := connected l
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply',edge]
      exact mul_ne_zero (by cases s ((⇑next)^[n] i) <;> simp [bitSign]) ih
  exact ring_telescope next (fun l => R l 0 j) (fun l => bitSign (s l))
    propagate (fun l => edge l j)

theorem signed_fake (p q h x y : ℝ) (hh : 2*h = q-p) :
    (![x*h,y*h,p+h] : V3) = ![(-x)*(-h),(-y)*(-h),q+(-h)] := by
  funext i; fin_cases i <;> simp; linarith


def spin (s : Bool) : M3 := diagonal ![bitSign s,bitSign s,1]
theorem spin_proper (s : Bool) : Proper (spin s) := by
  constructor
  · rw [spin,diagonal_transpose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i; fin_cases i <;> cases s <;> norm_num [bitSign]
  · rw [spin,det_diagonal,Fin.prod_univ_three]
    cases s <;> norm_num [bitSign] <;> rfl

theorem pair_forces_row {U V : M3} (hu : Proper U) (hv : Proper V) (s : Bool)
    (t : V3)
    (one : ∀ i, matchRay (V*Uᵀ) (spin s) rayBasis t (axis3 i))
    (two : ∀ i j, i ≠ j → matchRay (V*Uᵀ) (spin s) rayBasis t (axis3 i + axis3 j)) :
    ∀ j, V 0 j = bitSign s * U 0 j := by
  have he := six_matches (proper_product hv (proper_transpose hu)) (spin_proper s)
    basis_checked.1 one two
  have hw := congrArg (fun F => F*U) he
  simp only [Matrix.mul_assoc,hu.1,Matrix.mul_one] at hw
  intro j
  conv => lhs; rw [hw]
  rw [spin,diagonal_mul]; rfl

omit [DecidableEq K] in
theorem ring_matches_sign (next : K ≃ K) (R : K → M3) (hr : ∀ l, Proper (R l))
    (s : K → Bool) (t : K → V3) (i : K) (connected : ∀ l, ∃ n : ℕ, (⇑next)^[n] i = l)
    (one : ∀ l j, matchRay (R (next l)*(R l)ᵀ) (spin (s l)) rayBasis (t l) (axis3 j))
    (two : ∀ l j k, j ≠ k → matchRay (R (next l)*(R l)ᵀ) (spin (s l)) rayBasis (t l)
      (axis3 j + axis3 k)) : handSign s = 1 := by
  apply ring_necessary next R hr s _ i connected
  exact fun l => pair_forces_row (hr l) (hr _) (s l) (t l) (one l) (two l)
end ObsGeom
