import OSGFull.ChainPolyVarMin
open Finset
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type}
def joinAt (i : Node T) (w a : Plan ι Z) : Plan ι Z :=
  (fun j => if j.val ≤ i.val then w.1 j else a.1 j,
   fun j => if j.val < i.val then w.2 j else a.2 j)

theorem join_cost (L : Stage ι Z) (i : Node T) (w a : Plan ι Z) (h : w.1 i = a.1 i) :
    cost L (joinAt i w a) = before L i w + cost L a - before L i a := by
  simp only [before,cost,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val < i.val
  · have h₁ : j.castSucc ≤ i := hj.le
    have h₂ : j.succ ≤ i := show j.val+1 ≤ i.val by omega
    simp [entry,joinAt,hj,h₁,h₂]
  have he (k : Node T) (hk : i.val ≤ k.val) :
      (if k.val ≤ i.val then w.1 k else a.1 k) = a.1 k := by
    split
    · rename_i e
      rw [Fin.ext (le_antisymm e hk),h]
    rfl
  rw [if_neg hj,if_neg hj,zero_add,sub_zero]
  unfold entry
  simp only [joinAt,if_neg hj]
  rw [he j.castSucc (by simpa using le_of_not_gt hj),he j.succ (by simp; omega)]

theorem unique_prefix (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j)) (L : Stage ι Z)
    (a : Plan ι Z) (ha : a ∈ domain K S)
    (hm : ∀ u ∈ domain K S, u ≠ a → cost L a < cost L u)
    (i : Node T) (w : Plan ι Z) (hw : w ∈ fiber K S i (a.1 i))
    (h : before L i w ≤ before L i a) :
    (∀ j : Node T, j.val ≤ i.val → w.1 j = a.1 j) ∧
    (∀ j : Fin T, j.val < i.val → w.2 j = a.2 j) := by
  have hj : joinAt i w a ∈ domain K S := by
    constructor
    · intro j
      simp only [joinAt]
      split
      · exact hw.1.1 j
      exact ha.1 j
    · intro j
      simp only [joinAt]
      split
      · exact hw.1.2 j
      exact ha.2 j
  have he : joinAt i w a = a := by
    by_contra hn
    have ht := hm _ hj hn
    rw [join_cost _ _ _ _ hw.2] at ht
    linarith
  constructor
  · intro j hj
    simpa [joinAt,show j ≤ i from hj] using congrArg (fun u : Plan ι Z => u.1 j) he
  · intro j hj
    simpa [joinAt,hj] using congrArg (fun u : Plan ι Z => u.2 j) he

end OSG.ChainPolyVar
