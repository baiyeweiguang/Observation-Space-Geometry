import OSGFull.TrainBase
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


theorem constant_segment (p : Path k J) (a b : Fin (k+1)) (hab : a.val ≤ b.val)
    (h : ∀ i : Fin k, a.val ≤ i.val → i.val < b.val → p i.castSucc = p i.succ) :
    p a = p b := by
  obtain ⟨b,hb⟩ := b
  change a.val ≤ b at hab
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb' ih =>
    let i : Fin k := ⟨b,by omega⟩
    exact (ih (by omega) (fun j hj hj' => h j hj (Nat.lt_succ_of_lt hj'))).trans
      (h i hb' (by simp [i]))

def broadcast (m : Fin k) (l r : J) : Path k J :=
  fun i => if i.val ≤ m.val then l else r

theorem propagated (m : Fin k) (p : Path k J)
    (h : ∀ i : Fin k, i ≠ m → p i.castSucc = p i.succ) :
    p = broadcast m (p m.castSucc) (p m.succ) := by
  funext j
  unfold broadcast
  split
  next hj =>
    apply constant_segment p j m.castSucc hj
    intro i _ hi
    exact h i (fun e => (show i.val < m.val from hi).ne (congrArg Fin.val e))
  next hj =>
    symm
    apply constant_segment p m.succ j (by simp; omega)
    intro i hi _
    exact h i (fun e => (show m.val < i.val from hi).ne (congrArg Fin.val e.symm))

def reading (m : Fin k) (e : Fin k ≃ I) (f : I → J → Camera → ℝ)
    (g : J → J → Camera → ℝ) (x : Pose I) (p : Path k J) :=
  ∑ i : Fin k, if i = m then g (p i.castSucc) (p i.succ) (x (e i))
    else f (e i) (p i.succ) (x (e i))

def score (m : Fin k) (e : Fin k ≃ I) (f : I → J → Camera → ℝ)
    (g : J → J → Camera → ℝ) (x : Pose I) (l r : J) :=
  g l r (x (e m)) + ∑ i ∈ Finset.univ.erase m,
    f (e i) (if i.val < m.val then l else r) (x (e i))

theorem broadcast_score (m : Fin k) (e : Fin k ≃ I) (f : I → J → Camera → ℝ)
    (g : J → J → Camera → ℝ) (x : Pose I) (l r : J) :
    reading m e f g x (broadcast m l r) = score m e f g x l r := by
  unfold reading score
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  congr 1
  · simp [broadcast]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [if_neg (Finset.mem_erase.mp hi).1,broadcast,Fin.val_succ,Nat.succ_le_iff]

theorem reading_bound (m : Fin k) (e : Fin k ≃ I) (f : I → J → Camera → ℝ)
    (g : J → J → Camera → ℝ) (x : Pose I) (p : Path k J) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j, |f i j (x i)| ≤ B) :
    score m e f g x (p m.castSucc) (p m.succ) ≤ reading m e f g x p + k * (2*B) := by
  rw [← broadcast_score,reading,reading]
  rw [show (k:ℝ) * (2*B) = ∑ _i : Fin k, 2*B by simp,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = m
  · subst i
    simp [broadcast,hB]
  · rw [if_neg hi,if_neg hi]
    apply (abs_le.mp (hb _ _)).2.trans
    linarith [(abs_le.mp (hb (e i) (p i.succ))).1]

end OSG.Train
