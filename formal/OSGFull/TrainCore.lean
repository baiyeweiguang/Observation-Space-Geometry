import OSGFull.TrainPropagation
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


theorem local_bound [Fintype I] [Fintype J] (S : Boxes I) (hs : Windows S)
    (f : I → J → Camera → ℝ) (hc : ∀ i j, ContinuousOn (f i j) (S i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ box S, ∀ i j, |f i j (x i)| ≤ B := by
  choose b hb using fun i j => (hs.compact i).exists_bound_of_continuousOn (hc i j)
  refine ⟨∑ i, ∑ j, |b i j|,by positivity,?_⟩
  intro x hx i j
  rw [← Real.norm_eq_abs]
  apply (hb i j _ (hx i)).trans
  apply (le_abs_self _).trans
  apply le_trans _ (Finset.single_le_sum (f := fun k => ∑ t, |b k t|)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun t => |b i t|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

theorem realize [Fintype J] (S : Boxes I) (hs : Windows S) (K : Pose I → ℝ)
    (m : Fin k) (e : Fin k ≃ I) (f : I → J → Camera → ℝ) (g : J → J → Camera → ℝ)
    (hc : ∀ i j, ContinuousOn (f i j) (S i)) (ε : ℝ)
    (h : ∀ x ∈ box S, (∀ l r, K x ≤ score m e f g x l r) ∧
      ∃ l r, score m e f g x l r ≤ K x + ε) : Model K S e J 0 ε := by
  classical
  letI : Fintype I := Fintype.ofEquiv (Fin k) e
  obtain ⟨B,hB,hb⟩ := local_bound S hs f hc
  let H := (k:ℝ) * (2*B)
  have hH : 0 ≤ H := by unfold H; positivity
  let fee (i : Fin k) (l r : J) := if i = m ∨ l = r then (0:ℝ) else H
  let c : Core k J := fun i x l r =>
    (if i = m then g l r x else f (e i) r x) + fee i l r
  have he (x : Pose I) (p : Path k J) : energy e c x p =
      reading m e f g x p + ∑ i : Fin k, fee i (p i.castSucc) (p i.succ) := by
    simp only [energy,c,reading,Finset.sum_add_distrib]
  have hpay (x : Pose I) (l r : J) :
      energy e c x (broadcast m l r) = score m e f g x l r := by
    rw [he,broadcast_score,add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    unfold fee
    apply if_pos
    by_cases h₁ : i = m
    · exact Or.inl h₁
    right
    have h₂ : i.val ≠ m.val := fun h' => h₁ (Fin.ext h')
    simp only [broadcast,Fin.coe_castSucc,Fin.val_succ]
    split_ifs <;> first | rfl | omega
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨hlo,l,r,hi⟩ := h x hx
  refine ⟨?_,broadcast m l r,(hpay x l r).le.trans hi⟩
  intro p
  rw [sub_zero]
  by_cases hh : ∀ i : Fin k, i ≠ m → p i.castSucc = p i.succ
  · rw [propagated m p hh,hpay]
    exact hlo _ _
  push Not at hh
  obtain ⟨i,him,hi⟩ := hh
  rw [he]
  apply (hlo (p m.castSucc) (p m.succ)).trans
  apply (reading_bound m e f g x p B hB (hb x hx)).trans
  apply add_le_add_right
  have heq : H = fee i (p i.castSucc) (p i.succ) := by simp [fee,him,hi]
  exact heq.le.trans (Finset.single_le_sum
    (f := fun j => fee j (p j.castSucc) (p j.succ))
    (fun j _ => by dsimp only [fee]; split <;> positivity) (Finset.mem_univ i))

end OSG.Train
