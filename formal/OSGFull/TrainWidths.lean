import OSGFull.TrainComplete
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


abbrev Sizes (k : ℕ) := Fin (k+1) → ℕ

abbrev Letters (d : Sizes k) := (i : Fin (k+1)) → Fin (d i)

abbrev LocalCost (d : Sizes k) :=
  (i : Fin k) → Camera → Fin (d i.castSucc) → Fin (d i.succ) → ℝ

def sumCost (e : Fin k ≃ I) (d : Sizes k) (c : LocalCost d)
    (x : Pose I) (p : Letters d) := ∑ i, c i (x (e i)) (p i.castSucc) (p i.succ)

def Flex (K : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I) (m : ℕ) (α β : ℝ) : Prop :=
  ∃ d : Sizes k, d 0 = 1 ∧ d (Fin.last k) = 1 ∧ (∀ i, 0 < d i ∧ d i ≤ m) ∧
    ∃ c : LocalCost d, ∀ x ∈ box S, (∀ p, K x - α ≤ sumCost e d c x p) ∧
      ∃ p, sumCost e d c x p ≤ K x + β

variable {F : Pose I → ℝ} {S : Boxes I} {e : Fin k ≃ I} {m : ℕ} {α β : ℝ}

theorem Flex.pad (h : Flex F S e m α β) : Model F S e (Fin m) α β := by
  obtain ⟨d,_,_,hd,c,hc⟩ := h
  let q (i : Fin (k+1)) (j : Fin m) : Fin (d i) :=
    if h : j.val < d i then ⟨j.val,h⟩ else ⟨0,(hd i).1⟩
  let c' : Core k (Fin m) := fun i x l r => c i x (q i.castSucc l) (q i.succ r)
  have he (p : Letters d) (i : Fin (k+1)) : q i (Fin.castLE (hd i).2 (p i)) = p i := by
    simp [q,(p i).isLt]
  refine ⟨c',?_⟩
  intro x hx
  obtain ⟨hlo,p,hp⟩ := hc x hx
  refine ⟨fun w => hlo (fun i => q i (w i)),fun i => Fin.castLE (hd i).2 (p i),?_⟩
  simpa only [energy,c',he,sumCost] using hp

theorem paste (hk : 0 < k) (d : Sizes k) (q : ∀ i, Fin m → Fin (d i))
    (hi : ∀ i : Fin (k+1), 0 < i.val → i.val < k → Function.Injective (q i))
    (p : Letters d) (l r : Fin k → Fin m)
    (hl : ∀ i : Fin k, q i.castSucc (l i) = p i.castSucc) (hr : ∀ i : Fin k, q i.succ (r i) = p i.succ) :
    ∃ w : Path k (Fin m), ∀ i : Fin k, w i.castSucc = l i ∧ w i.succ = r i := by
  let a : Fin k := ⟨0,hk⟩
  let w : Path k (Fin m) := Fin.cons (l a) r
  refine ⟨w,fun i => ⟨?_,by simp [w]⟩⟩
  by_cases h : i.val = 0
  · have he : i = a := Fin.ext h
    rw [he]
    rfl
  let j : Fin k := ⟨i.val-1,by omega⟩
  have he : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
  apply hi i.castSucc (by simp; omega) i.isLt
  rw [hl,he]
  simp only [w,Fin.cons_succ]
  exact hr j

theorem shrink_maps (k m : ℕ) (hm : 0 < m) :
    ∃ d : Sizes k, d 0 = 1 ∧ d (Fin.last k) = 1 ∧ (∀ i, 0 < d i ∧ d i ≤ m) ∧
      ∃ q : ∀ i, Fin m → Fin (d i), (∀ i, Function.Surjective (q i)) ∧
        ∀ i : Fin (k+1), 0 < i.val → i.val < k → Function.Injective (q i) := by
  let d : Sizes k := fun i => if 0 < i.val ∧ i.val < k then m else 1
  have hd (i : Fin (k+1)) : 0 < d i ∧ d i ≤ m := by unfold d; split <;> omega
  let q (i : Fin (k+1)) (j : Fin m) : Fin (d i) :=
    if h : j.val < d i then ⟨j.val,h⟩ else ⟨0,(hd i).1⟩
  refine ⟨d,by simp [d],by simp [d],hd,q,?_,?_⟩
  · intro i j
    exact ⟨Fin.castLE (hd i).2 j,by simp [q,j.isLt]⟩
  · intro i h₁ h₂ j l h
    have hq (b : Fin m) : (q i b).val = b.val := by
      have hj : b.val < d i := by rw [show d i = m from if_pos ⟨h₁,h₂⟩]; exact b.isLt
      simp [q,hj]
    exact Fin.ext ((hq j).symm.trans ((congrArg Fin.val h).trans (hq l)))

end OSG.Train
