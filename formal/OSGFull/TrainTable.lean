import OSGFull.TrainDictionary
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def ledger (s : Finset I) (f : I → J → Camera → ℝ) (a : I → J) (x : Pose I) :=
  ∑ i ∈ s, f i (a i) (x i)

def costs (K : Pose I → ℝ) (S : Boxes I) (s : Finset I) (f : I → J → Camera → ℝ)
    (a : I → J) (x : Pose I) : Set ℝ :=
  {t | ∃ y ∈ box S, (∀ i ∉ s, x i = y i) ∧ K y - ledger s f a y = t}

def offset (K : Pose I → ℝ) (S : Boxes I) (s : Finset I) (f : I → J → Camera → ℝ)
    (a : I → J) (x : Pose I) := sSup (costs K S s f a x)

variable {S : Boxes I} {K : Pose I → ℝ} {s : Finset I} {f : I → J → Camera → ℝ}
  {a b : I → J} {x y : Pose I} {ε : ℝ}

theorem ledger_eq (ha : ∀ i ∈ s, a i = b i) (hx : ∀ i ∈ s, x i = y i) :
    ledger s f a x = ledger s f b y := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [ha i hi,hx i hi]

theorem offset_eq (ha : ∀ i ∈ s, a i = b i) (hx : ∀ i ∉ s, x i = y i) :
    offset K S s f a x = offset K S s f b y := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨z,hz,h,e⟩
    refine ⟨z,hz,fun i hi => (hx i hi).symm.trans (h i hi),?_⟩
    rwa [← ledger_eq (x := z) ha (fun _ _ => rfl)]
  · rintro ⟨z,hz,h,e⟩
    refine ⟨z,hz,fun i hi => (hx i hi).trans (h i hi),?_⟩
    rwa [ledger_eq (x := z) ha (fun _ _ => rfl)]

theorem costs_mem (hx : x ∈ box S) : K x - ledger s f a x ∈ costs K S s f a x :=
  ⟨x,hx,fun _ _ => rfl,rfl⟩

variable [Fintype I]

theorem Dictionary.lower (h : Dictionary K S f ε) (hs : Windows S)
    (hc : ContinuousOn K (box S)) (hx : x ∈ box S) :
    K x ≤ ledger s f a x + offset K S s f a x := by
  have hf : ContinuousOn (ledger s f a) (box S) := by
    apply continuousOn_finset_sum (f := fun i (x : Pose I) => f i (a i) (x i)) s
    intro i _
    exact (h.1 i (a i)).comp (continuous_apply i).continuousOn (fun _ hm => hm i)
  have hb : BddAbove (costs K S s f a x) := by
    apply ((box_compact hs).bddAbove_image (hc.sub hf)).mono
    rintro _ ⟨y,hy,_,rfl⟩
    exact ⟨y,hy,rfl⟩
  rw [add_comm,← sub_le_iff_le_add]
  exact le_csSup hb (costs_mem hx)

theorem Dictionary.hit (h : Dictionary K S f ε) (s : Finset I) (hx : x ∈ box S) :
    ∃ a : I → J, ledger s f a x + offset K S s f a x ≤ K x + ε := by
  classical
  obtain ⟨a,ha⟩ := h.2 x hx
  refine ⟨a,?_⟩
  rw [add_comm,← le_sub_iff_add_le]
  apply csSup_le ⟨_,costs_mem hx⟩
  rintro _ ⟨y,hy,he,rfl⟩
  have hf : ∀ z, ledger s f a z + ledger sᶜ f a z = ∑ i, f i (a i) (z i) :=
    fun z => Finset.sum_add_sum_compl s _
  have hg : ledger sᶜ f a x = ledger sᶜ f a y :=
    ledger_eq (fun _ _ => rfl) (fun i hi => he i (Finset.mem_compl.mp hi))
  have ht := ha y hy
  rw [← hf y,← hf x,hg] at ht
  linarith

theorem Dictionary.cut [Fintype J] [Nonempty J] (h : Dictionary K S f ε) (hs : Windows S)
    (hc : ContinuousOn K (box S)) (s : Finset I) : Cut K S s (s → J) 0 ε := by
  classical
  let extend := fun (a : s → J) (i : I) =>
    if hi : i ∈ s then a ⟨i,hi⟩ else Classical.arbitrary J
  apply to_cut (f := fun a => ledger s f (extend a)) (g := fun a => offset K S s f (extend a))
  refine ⟨fun _ _ _ he => ledger_eq (fun _ _ => rfl) he,
    fun _ _ _ he => offset_eq (fun _ _ => rfl) he,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := h.hit s hx
  let b : s → J := fun i => a i.val
  have hb : ∀ i ∈ s, extend b i = a i := by intro i hi; simp [extend,b,hi]
  refine ⟨fun _ => by rw [sub_zero]; exact h.lower hs hc hx,b,?_⟩
  dsimp only
  rw [ledger_eq (x := x) hb (fun _ _ => rfl),offset_eq (x := x) hb (fun _ _ => rfl)]
  exact ha

end OSG.Train
