import Circuit.Count
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Circuit
open Finset IntermediateField

theorem distinct_sums_test {K G : Type*} [Field K] [CharZero K] [Fintype G] [Nonempty G]
    (u v : G → K) (c w : K) (hw : w ≠ 0)
    (hs : ∑ g,u g = ∑ g,v g) (he : ∀ g, w * (u g - v g) + c = 0)
    (i : G) : u i = v i := by
  have h : ∑ g, (w * (u g-v g) + c) = 0 := by simp [he]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hs,sub_self,mul_zero,zero_add,
      sum_const,card_univ,nsmul_eq_mul] at h
  have hz : (↑(Fintype.card G):K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc := (mul_eq_zero.mp h).resolve_left hz
  have e := he i
  rw [hc,add_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hw)

theorem single_gate {K L : Type*} [Field K] [Field L] [Algebra K L] (x : L)
    (hx : IsIntegral K x) (q : Polynomial K) (hq : q ≠ 0) (he : Polynomial.aeval x q = 0)
    {b : ℕ} (hb : q.natDegree ≤ b) : Module.finrank K K⟮x⟯ ≤ b := by
  rw [IntermediateField.adjoin.finrank hx]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K x he) hq).trans hb

theorem tower_step (K L E : Type*) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E] :
    Module.finrank K L * Module.finrank L E = Module.finrank K E :=
  Module.finrank_mul_finrank K L E

theorem intermediate_divides (K L E : Type*) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E] :
    Module.finrank K L ∣ Module.finrank K E :=
  ⟨_,(tower_step K L E).symm⟩

theorem prime_bound {p b : ℕ} (hp : p.Prime) (ds : List ℕ)
    (h : ∀ d ∈ ds, 0 < d ∧ d ≤ b) (hd : p ∣ ds.prod) : p ≤ b := by
  induction ds with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a as ih =>
    rw [List.prod_cons,hp.dvd_mul] at hd
    rcases hd with ha | ha
    · obtain ⟨hl,hu⟩ := h a (by simp)
      exact (Nat.le_of_dvd hl ha).trans hu
    · exact ih (fun d e => h d (List.mem_cons_of_mem _ e)) ha

theorem obstruction (b : ℕ) (ds : List ℕ)
    (h : ∀ d ∈ ds, 0 < d ∧ d ≤ b) : ¬ deg b.factorial ∣ ds.prod := by
  obtain ⟨p,hp,hd,hb⟩ := large_prime b
  exact fun he => hb.not_ge (prime_bound hp ds h (dvd_trans hd he))

theorem value_recovery {K : Type*} [Field K] (L : Subfield K) {s t dm : K}
    (ht : t ∈ L) (hd : dm ∈ L) (he : dm = -t - s) : s ∈ L := by
  have h : s = -t-dm := by rw [he]; ring
  rw [h]
  exact L.sub_mem (L.neg_mem ht) hd

end Circuit
