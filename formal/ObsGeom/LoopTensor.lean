import ObsGeom.RingParity
import ObsGeom.TraceLimit
/-! Algebraic reduction of cyclic compatibility to a shared finite index,
and a rank obstruction for any linear state passed through a cut. -/
noncomputable section
namespace ObsGeom
open Finset Matrix
variable {I G F B : Type*} [Fintype I] [AddCommGroup G] [Fintype G] [Field F]

omit [Fintype G] [Fintype I] in
theorem character_product (χ : G → F) (unit : χ 0 = 1)
    (law : ∀ x y, χ (x+y) = χ x * χ y) (s : Finset I) (a : I → G) :
    χ (∑ i ∈ s, a i) = ∏ i ∈ s, χ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unit]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,law,ih]

theorem cyclic_copy [DecidableEq G] (χ : G → G → F)
    (unit : ∀ j, χ j 0 = 1) (law : ∀ j x y, χ j (x+y) = χ j x * χ j y)
    (orth : ∀ x, (∑ j, χ j x) = if x = 0 then (Fintype.card G : F) else 0)
    (a : I → G) :
    (∑ j, ∏ i, χ j (a i)) =
      if ∑ i, a i = 0 then (Fintype.card G : F) else 0 := by
  rw [← orth]
  exact sum_congr rfl fun j _ => (character_product (χ j) (unit j) (law j) univ a).symm

theorem binary_copy (a : I → Bool) [DecidableEq I] :
    (if handSign a = 1 then (1:ℝ) else 0) = (1 + ∏ i, bitSign (a i))/2 := by
  have h : handSign a ^ 2 = 1 := by
    unfold handSign
    rw [← Finset.prod_pow]
    apply prod_eq_one
    intro i _; cases a i <;> norm_num [bitSign]
  change _ = (1+handSign a)/2
  rcases sq_eq_one_iff.mp h with he|he <;> rw [he] <;> norm_num

omit [AddCommGroup G] [Fintype G] in
theorem cut_capacity [Fintype B] [DecidableEq I]
    (A : Matrix I B F) (D : Matrix B I F) (h : A*D = 1) :
    Fintype.card I ≤ Fintype.card B := by
  have hi : Function.Injective D.mulVecLin := by
    intro x y he
    have e := congrArg (fun v => A *ᵥ v) he
    change A *ᵥ (D *ᵥ x) = A *ᵥ (D *ᵥ y) at e
    simpa only [mulVec_mulVec,h,one_mulVec] using e
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem cyclic_cut [DecidableEq G] [Fintype B]
    (A : Matrix G B F) (D : Matrix B G F)
    (h : ∀ i j, (A*D) i j = if i + (-j) = 0 then 1 else 0) :
    Fintype.card G ≤ Fintype.card B := by
  apply cut_capacity A D
  ext i j
  simp only [h,← sub_eq_add_neg,sub_eq_zero,Matrix.one_apply]

theorem local_translation_obstruction (z : I → ℝ) (p : I → Bool)
    (hz : ∀ i, 0 < z i) (a : I) (ha : p a = true) :
    ¬(∑ i, if p i then z i else 0) = 0 := by
  have hp (i) : 0 ≤ if p i then z i else 0 := by
    split; exact (hz i).le; exact le_rfl
  intro h
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h a (mem_univ _)
  rw [ha,if_pos rfl] at he
  exact (hz a).ne' he

theorem force_step {U V Q : M3} (hu : Proper U) (hv : Proper V) (hq : Proper Q)
    (t : V3)
    (one : ∀ i, matchRay (V * Uᵀ) Q rayBasis t (axis3 i))
    (two : ∀ i j, i ≠ j → matchRay (V * Uᵀ) Q rayBasis t (axis3 i + axis3 j)) :
    V = Q * U := by
  have e := six_matches (proper_product hv (proper_transpose hu)) hq
    basis_checked.1 one two
  rw [← e,Matrix.mul_assoc,hu.1,Matrix.mul_one]

def cycleWord (Q : ℕ → M3) : ℕ → M3
  | 0 => 1
  | n+1 => Q n * cycleWord Q n

theorem forced_cycle (Q U : ℕ → M3) (n : ℕ) (h0 : Proper (U 0))
    (step : ∀ k, k < n → U (k+1) = Q k * U k) (closed : U n = U 0) :
    cycleWord Q n = 1 := by
  have he (k : ℕ) (hk : k ≤ n) : U k = cycleWord Q k * U 0 := by
    induction k with
    | zero => rw [cycleWord,Matrix.one_mul]
    | succ k ih =>
      rw [step k hk,ih (by omega),cycleWord,Matrix.mul_assoc]
  have v := congrArg (fun A => A*(U 0)ᵀ) ((he n le_rfl).symm.trans closed)
  have h : U 0 * (U 0)ᵀ = 1 := Matrix.mul_eq_one_comm.mp h0.1
  simpa only [Matrix.mul_assoc,h,Matrix.mul_one] using v
end ObsGeom
