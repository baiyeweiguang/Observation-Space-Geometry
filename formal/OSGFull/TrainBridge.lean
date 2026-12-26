import OSGFull.TrainCut
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def segment (e : Fin k ≃ I) (c : Core k J) (n : Fin (k+1)) (b : Bool)
    (x : Pose I) (p : Path k J) :=
  ∑ i : Fin k, if decide (i.val < n.val) = b then
    c i (x (e i)) (p i.castSucc) (p i.succ) else 0

theorem splice (e : Fin k ≃ I) (c : Core k J) (n : Fin (k+1)) (x : Pose I)
    (p q : Path k J) (h : p n = q n) :
    segment e c n true x p + segment e c n false x q =
      energy e c x (fun i => if i.val ≤ n.val then p i else q i) := by
  unfold segment energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < n.val
  · simp [hi,hi.le,show i.val + 1 ≤ n.val by omega]
  have he : (if i.val ≤ n.val then p i.castSucc else q i.castSucc) =
      q i.castSucc := by
    split
    · have hei : i.castSucc = n := Fin.ext (by simp; omega)
      rw [hei,h]
    · rfl
  dsimp only [Fin.coe_castSucc]
  rw [he]
  simp [hi,show ¬i.val + 1 ≤ n.val by omega]

theorem rejoin (e : Fin k ≃ I) (c : Core k J) (n : Fin (k+1))
    (x : Pose I) (p : Path k J) :
    segment e c n true x p + segment e c n false x p = energy e c x p := by
  simpa only [ite_self] using splice e c n x p p rfl

theorem seg_min [Fintype J] (e : Fin k ≃ I) (c : Core k J) (n : Fin (k+1)) (b : Bool) :
    ∃ f : J → Pose I → ℝ,
      (∀ j x, ∃ p : Path k J, p n = j ∧ f j x = segment e c n b x p) ∧
      ∀ x (p : Path k J), f (p n) x ≤ segment e c n b x p := by
  classical
  have h (j : J) : ∃ u : Pose I → Path k J, (∀ x, u x n = j) ∧
      ∀ x (p : Path k J), p n = j → segment e c n b x (u x) ≤ segment e c n b x p := by
    letI : Nonempty {p : Path k J // p n = j} := ⟨⟨fun _ => j,rfl⟩⟩
    obtain ⟨w,hw⟩ := winner (fun p : {p : Path k J // p n = j} => fun x =>
      segment e c n b x p.val)
    exact ⟨fun x => (w x).val,fun x => (w x).property,fun x p hp => hw x ⟨p,hp⟩⟩
  choose u hu hv using h
  exact ⟨fun j x => segment e c n b x (u j x),
    fun j x => ⟨u j x,hu j x,rfl⟩,fun x p => hv _ x p rfl⟩

theorem seg_eq (e : Fin k ≃ I) (c : Core k J) (n : Fin (k+1)) (b : Bool)
    (f : J → Pose I → ℝ)
    (h₁ : ∀ j x, ∃ p : Path k J, p n = j ∧ f j x = segment e c n b x p)
    (h₂ : ∀ x (p : Path k J), f (p n) x ≤ segment e c n b x p)
    (j : J) (x y : Pose I) (he : ∀ i : Fin k, decide (i.val < n.val) = b →
      x (e i) = y (e i)) : f j x = f j y := by
  have h (p : Path k J) : segment e c n b x p = segment e c n b y p := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : decide (i.val < n.val) = b
    · rw [he i hi]
    · simp only [if_neg hi]
  obtain ⟨p,hp,hpx⟩ := h₁ j x
  obtain ⟨q,hq,hqy⟩ := h₁ j y
  have ha := h₂ x q
  have hb := h₂ y p
  rw [hq,h,← hqy] at ha
  rw [hp,← h,← hpx] at hb
  exact le_antisymm ha hb

theorem Model.cut [Fintype J] [Nonempty J] {K : Pose I → ℝ} {S : Boxes I}
    {e : Fin k ≃ I} {α β : ℝ} (h : Model K S e J α β) (n : ℕ) (hn : n ≤ k) :
    Cut K S (initial e n) J α β := by
  let a : Fin (k+1) := ⟨n,by omega⟩
  obtain ⟨c,h⟩ := h
  obtain ⟨f,hf,hf'⟩ := seg_min e c a true
  obtain ⟨g,hg,hg'⟩ := seg_min e c a false
  apply to_cut (f := f) (g := g)
  refine ⟨?_,?_,?_⟩
  · intro j x y he
    exact seg_eq e c a true f hf hf' j x y fun i hi =>
      he (e i) ((mem_initial e n i).mpr (of_decide_eq_true hi))
  · intro j x y he
    exact seg_eq e c a false g hg hg' j x y fun i hi =>
      he (e i) (fun hh => of_decide_eq_false hi ((mem_initial e n i).mp hh))
  intro x hx
  constructor
  · intro j
    obtain ⟨p,hp,hpx⟩ := hf j x
    obtain ⟨q,hq,hqx⟩ := hg j x
    rw [hpx,hqx,splice e c a x p q (hp.trans hq.symm)]
    exact (h x hx).1 _
  · obtain ⟨p,hp⟩ := (h x hx).2
    exact ⟨p a,(add_le_add (hf' x p) (hg' x p)).trans ((rejoin e c a x p).le.trans hp)⟩

end OSG.Train
