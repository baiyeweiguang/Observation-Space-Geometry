import OSGFull.TrainWidths
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

variable {F : Pose I → ℝ} {S : Boxes I} {e : Fin k ≃ I} {m : ℕ} {α β : ℝ}

theorem endpoint_min (d : Sizes k) (q : ∀ i, Fin m → Fin (d i))
    (hq : ∀ i, Function.Surjective (q i)) (c : Core k (Fin m)) :
    ∃ g : LocalCost d,
      (∀ i x l r, g i x (q i.castSucc l) (q i.succ r) ≤ c i x l r) ∧
      ∀ i x a b, ∃ l r, q i.castSucc l = a ∧ q i.succ r = b ∧ g i x a b = c i x l r := by
  have h (i : Fin k) (x : Camera) (a : Fin (d i.castSucc)) (b : Fin (d i.succ)) :
      ∃ t : ℝ, (∀ l r, q i.castSucc l = a → q i.succ r = b → t ≤ c i x l r) ∧
        ∃ l r, q i.castSucc l = a ∧ q i.succ r = b ∧ t = c i x l r := by
    let s := Finset.univ.filter fun p : Fin m × Fin m =>
      q i.castSucc p.1 = a ∧ q i.succ p.2 = b
    obtain ⟨l,hl⟩ := hq i.castSucc a
    obtain ⟨r,hr⟩ := hq i.succ b
    have hn : s.Nonempty := ⟨(l,r),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hr⟩⟩
    obtain ⟨p,hp,he⟩ := Finset.exists_min_image s (fun p => c i x p.1 p.2) hn
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨_,fun u v hu hv => he (u,v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv⟩),
      p.1,p.2,ha,hb,rfl⟩
  choose g hg hget using h
  exact ⟨g,fun i x l r => hg i x _ _ l r rfl rfl,hget⟩

theorem Model.clamp (h : Model F S e (Fin m) α β) (hk : 0 < k) (hm : 0 < m) :
    Flex F S e m α β := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hfirst,hlast,hd,q,hq,hi⟩ := shrink_maps k m hm
  obtain ⟨g,hg,hget⟩ := endpoint_min d q hq c
  refine ⟨d,hfirst,hlast,hd,g,?_⟩
  intro x hx
  obtain ⟨hlo,w,hw⟩ := hc x hx
  constructor
  · intro p
    choose l r hl hr he using fun i : Fin k => hget i (x (e i)) (p i.castSucc) (p i.succ)
    obtain ⟨v,hv⟩ := paste hk d q hi p l r hl hr
    apply (hlo v).trans
    apply Finset.sum_le_sum
    intro i _
    rw [(hv i).1,(hv i).2,he]
  · refine ⟨fun i => q i (w i),le_trans ?_ hw⟩
    exact Finset.sum_le_sum fun i _ => hg _ _ _ _

theorem widths_iff (hk : 0 < k) (hm : 0 < m) :
    Model F S e (Fin m) α β ↔ Flex F S e m α β :=
  ⟨fun h => h.clamp hk hm,Flex.pad⟩

def Bonds (F : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I)
    (ε : ℝ) (oneSided : Bool) : Set ℕ :=
  {m | Flex F S e m (if oneSided then 0 else ε) ε}

theorem bond_counts (F : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I)
    (hk : 0 < k) (ε : ℝ) (b : Bool) :
    Bonds F S e ε b = counts (Model F S e) ε b := by
  ext m
  constructor
  · intro h
    change Flex F S e m _ _ at h
    refine ⟨?_,h.pad⟩
    obtain ⟨d,_,_,hd,_⟩ := h
    exact (hd 0).1.trans_le (hd 0).2
  · rintro ⟨hm,h⟩
    exact h.clamp hk hm

theorem Complete.standard [Fintype I] [DecidableEq I] {N : ℕ}
    (h : Complete F S N) (e : Fin k ≃ I) (hk : 0 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ oneSided : Bool,
      ∃ m : ℕ, IsLeast (Bonds F S e ε oneSided) m ∧
        c * (Real.sqrt ε)⁻¹ ^ (min (3*N) (6*(k/2))) ≤ m ∧
          m ≤ C * (Real.sqrt ε)⁻¹ ^ (min (3*N) (6*(k/2))) := by
  simpa only [bond_counts F S e hk,Law] using h.2 k e

end OSG.Train
