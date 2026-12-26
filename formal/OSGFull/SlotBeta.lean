import OSGFull.SlotPeak
open Set Filter OSG.Train OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def total (L : I → Camera × Z → ℝ) (b : Pose I × Z) := ∑ i, L i (b.1 i,b.2)
def reward (L : I → Camera × Z → ℝ) (A : I → ℝ) (i : I) (p : Camera) (w : Z) (x : Camera) :=
  L i (x,w) - charge (A i) p x
def beta (L : I → Camera × Z → ℝ) (S : Boxes I) (A : I → ℝ) (i : I) (b : Camera × Z) :=
  sSup (reward L A i b.1 b.2 '' S i)

variable {S : Boxes I} {L : I → Camera × Z → ℝ} {A : I → ℝ} {z : Z} {p x : Pose I}

theorem total_two {W : Set Z} {F : Pose I → ℝ} (h : Latent F S W L) :
    ∀ b ∈ box S ×ˢ W, ContDiffAt ℝ 2 (total L) b := by
  intro b hb
  apply ContDiffAt.sum
  intro i _
  exact (h.smooth i _ ⟨hb.1 i,hb.2⟩).comp (f := fun c : Pose I × Z => (c.1 i,c.2)) b
    (by fun_prop)

theorem total_smooth (hl : ∀ i, Smooth (L i) (0,z)) : Smooth (total L) (0,z) := by
  have he (i : I) : Smooth (fun b : Pose I × Z => L i (b.1 i,b.2)) (0,z) :=
    Smooth.comp (f := fun b : Pose I × Z => (b.1 i,b.2)) (g := L i) (a := (0,z)) (hl i)
      (Eventually.of_forall fun _ => by fun_prop)
  filter_upwards [eventually_all.mpr he] with b hb
  exact ContDiffAt.sum fun i _ => hb i

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem bill_eq (L : I → Camera × Z → ℝ) (A : I → ℝ) (p x : Pose I) (z : Z) :
    frozenCost (total L) A (p,z) x = -∑ i, reward L A i (p i) z (x i) := by
  simp only [frozenCost,penalty,total,reward,Pi.sub_apply,Finset.sum_sub_distrib,neg_sub]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem reward_best (hx : x ∈ box S)
    (hm : IsMinOn (frozenCost (total L) A (p,z)) (box S) x) (i : I) :
    IsMaxOn (reward L A i (p i) z) (S i) (x i) := by
  classical
  apply isMaxOn_iff.mpr
  intro y hy
  let u := Function.update x i y
  have hu : u ∈ box S := by
    intro j
    by_cases he : j=i
    · subst j;simpa [u] using hy
    · simpa [u,he] using hx j
  have hh := isMinOn_iff.mp hm u hu
  rw [bill_eq,bill_eq,neg_le_neg_iff,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => reward L A j (p j) z (x j)) (Finset.mem_univ i)] at hh
  have he : ∑ j ∈ Finset.univ.erase i, reward L A j (p j) z (u j) =
      ∑ j ∈ Finset.univ.erase i, reward L A j (p j) z (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show u j=x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [he,add_le_add_iff_right,show u i=y from Function.update_self _ _ _] at hh
  exact hh

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem beta_value (hx : x ∈ box S)
    (hm : IsMinOn (frozenCost (total L) A (p,z)) (box S) x) (i : I) :
    beta L S A i (p i,z) = reward L A i (p i) z (x i) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x i,hx i,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact isMaxOn_iff.mp (reward_best hx hm i) y hy

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem beta_sum (hx : x ∈ box S)
    (hm : IsMinOn (frozenCost (total L) A (p,z)) (box S) x) :
    ∑ i, beta L S A i (p i,z) = total L (x,z) - penalty A p x := by
  simp only [beta_value hx hm,total,reward,penalty,Finset.sum_sub_distrib]

theorem beta_smooth {g : Pose I × Z → Pose I} (h : Peak (total L) A S z g)
    (hl : ∀ i, Smooth (L i) (0,z)) (i : I) : Smooth (beta L S A i) (0,z) := by
  let e : Camera × Z → Pose I × Z := fun c => (fun _ => c.1,c.2)
  have he : Smooth e (0,z) := Eventually.of_forall fun _ => by unfold e;fun_prop
  have hg := h.smooth.comp (f := e) he
  let y : Camera × Z → Camera := fun c => g (e c) i
  have hy : Smooth y (0,z) := hg.mono fun _ ha => contDiffAt_pi.mp ha i
  have hy0 : y (0,z) = 0 := congrFun h.zero i
  have hw : Smooth (fun c : Camera × Z => (y c,c.2)) (0,z) :=
    hy.mono fun _ ha => ha.prodMk contDiffAt_snd
  have hu : Smooth (fun c : Camera × Z => L i (y c,c.2)) (0,z) :=
    Smooth.comp (f := fun c => (y c,c.2)) (g := L i) (by dsimp only;rw [hy0];exact hl i) hw
  apply smooth_eq (f := fun c => reward L A i c.1 c.2 (y c))
  · filter_upwards [hu,hy] with c hc hc'
    exact hc.sub ((charge_smooth (A i)).contDiffAt.comp
      (f := fun c : Camera × Z => (c.1,y c)) c (contDiffAt_fst.prodMk hc'))
  · filter_upwards [he.atPoint.continuousAt.eventually h.optimum] with c hc
    exact beta_value (p := (e c).1) (z := (e c).2) (interior_subset hc.1) hc.2 i

end OSG.Slot
