import CutRank.Rank
import Mathlib.Data.Fintype.Pi
namespace CutRank
noncomputable section
open Finset
variable {J I Z : Type*} [Fintype J]

def dist (u v : J → Bool) : ℝ := ∑ j, if u j = v j then (0:ℝ) else 1
def penalty (d : J → ℝ) (u v : J → Bool) : ℝ := ∑ j, if u j = v j then 0 else d j

theorem dist_refl (d : J → ℝ) (u : J → Bool) : penalty d u u=0 := by
  simp [penalty]

theorem dist_comm (u v : J → Bool) : dist u v=dist v u := by
  unfold dist
  apply sum_congr rfl
  intro i _
  by_cases h : u i=v i
  · simp [h]
  · simp [h,Ne.symm h]

theorem penalty_lb (d : J → ℝ) (a : ℝ) (ha : ∀ j,a≤d j) (u v : J → Bool) :
    a*dist u v ≤ penalty d u v := by
  unfold dist penalty
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  by_cases h : u j=v j
  · simp [h]
  · simpa [h] using ha j

theorem penalty_pos (d : J → ℝ) (hp : ∀ j,0<d j)
    {u v : J → Bool} (h : u≠v) : 0<penalty d u v := by
  unfold penalty
  have hn : ∃ j, u j≠v j := by
    by_contra! e
    exact h (funext e)
  obtain ⟨k,hk⟩ := hn
  refine sum_pos' ?_ ⟨k,mem_univ k,?_⟩
  · intro i _
    split_ifs
    · exact le_rfl
    · exact (hp i).le
  · simpa only [if_neg hk] using hp k

theorem code_rank [Fintype I] [Fintype Z] (word : I → J → Bool)
    (d : J → ℝ) (a e : ℝ) (ha : ∀ j,a≤d j)
    (sep : ∀ i j, i≠j → 2*e < a*dist (word i) (word j))
    (l r : I → ℝ) (g : I → I → ℝ)
    (err : ∀ i j, |g i j-(l i+r j+penalty d (word i) (word j))|≤e)
    (s : Split g Z) : Fintype.card I≤Fintype.card Z := by
  apply swap_rank (f:=fun i j => l i+r j+penalty d (word i) (word j)) s err id id
  intro i j h
  simp only [id_eq,dist_refl]
  linarith [sep i j h,sep j i h.symm,penalty_lb d a ha (word i) (word j),
    penalty_lb d a ha (word j) (word i)]

theorem full_rank [DecidableEq J] [Fintype Z] (d : J → ℝ) (hp : ∀ j,0<d j)
    (s : Split (penalty d) Z) : Fintype.card (J → Bool)≤Fintype.card Z := by
  apply swap_rank (f:=penalty d) (e:=0) s (fun _ _ => by simp) id id
  intro i j h
  simp only [id_eq,dist_refl]
  linarith [penalty_pos d hp h,penalty_pos d hp h.symm]

theorem code_rate (m B count : ℕ) (h : 2^m ≤ count*B)
    (hb : B^4 * 27^m ≤ (4^m)^4) : 27^m ≤ count^4*16^m := by
  have a := Nat.pow_le_pow_left h 4
  rw [mul_pow,← pow_mul,Nat.mul_comm m 4,pow_mul] at a
  have b := Nat.mul_le_mul_right (27^m) a
  rw [mul_assoc (count^4)] at b
  have c := b.trans (Nat.mul_le_mul_left _ hb)
  rw [← pow_mul (4:ℕ) m 4,Nat.mul_comm m 4,pow_mul (4:ℕ) 4 m,show (4:ℕ)^4=16*16 by decide,mul_pow] at c
  change 16^m*27^m ≤ count^4*(16^m*16^m) at c
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(16:ℕ)^m)
  convert c using 1
  ring

end
end CutRank
