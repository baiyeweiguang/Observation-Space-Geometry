import OSGFull.ExposureContact
noncomputable section
open Filter Set ObsGeom OSG.Contact
open scoped Topology
namespace OSG.Exposure
variable {I X S Z A B C : Type} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {R : S → S → Prop}

theorem open_cost (G : Region S A) (a : ℝ) : IsOpen (boSub (data G) a) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨w,b,⟨hx,rfl⟩,hb⟩
  filter_upwards [(G.openDomain w).mem_nhds hx,
    (G.regular w s hx).continuousAt.eventually (gt_mem_nhds hb)] with t ht he
  exact ⟨w,_,⟨ht,rfl⟩,he⟩

theorem values (G : Region S A) (D : Region S B)
    (h : bmResponse (data G) = bmResponse (data D))
    {F : S → C → ℝ → Prop} (hf : ∀ a, IsOpen (boSub F a)) :
    bmQuery (data G) F = bmQuery (data D) F := by
  funext t
  have he : boLower (boSub (data G)) = boLower (boSub (data D)) := h
  unfold bmQuery
  rw [bo_merge _ F (open_cost G) hf,bo_merge _ F (open_cost D) hf,he]

theorem winner_subset (G : Region S A) (D : Region S B) (F : Region S C)
    (h : bmResponse (data G) = bmResponse (data D))
    (ht : touch (data G) = touch (data D)) :
    bmWinners (data G) (data F) ⊆ bmWinners (data D) (data F) := by
  rintro s ⟨w,c,hw,hb⟩
  have hl : ∀ u y a, bcProd (data D) (data F) u y a → c ≤ a := by
    intro u y a ha
    by_contra! hc
    have hq : bmQuery (data D) (data F) c := ⟨u,y,a,ha,hc⟩
    rw [← values G D h (open_cost F)] at hq
    obtain ⟨t,z,b,hz,he⟩ := hq
    exact (hb _ _ _ hz).not_gt he
  have hx := (winners G F s c hb).mp ⟨w,hw⟩
  have he : boLower (boSub (data G)) = boLower (boSub (data D)) := h
  unfold atValue at hx
  rw [he,ht] at hx
  obtain ⟨w',hw'⟩ := (winners D F s c hl).mpr hx
  exact ⟨w',c,hw',hl⟩

theorem winning_sets (G : Region S A) (D : Region S B)
    (h : bmResponse (data G) = bmResponse (data D))
    (ht : touch (data G) = touch (data D)) (F : Region S C) :
    bmWinners (data G) (data F) = bmWinners (data D) (data F) :=
  Subset.antisymm (winner_subset G D F h ht) (winner_subset D G F h.symm ht.symm)

theorem positive (G : Region S A) : ∀ s w a, data G s w a → 0 ≤ a := by
  rintro s w a ⟨h,rfl⟩
  exact G.nonneg w s h

variable (P : ∀ s : S, Test I X S Z R s)
theorem read_all (G : Region S A) (D : Region S B)
    (hg : preserved R (data G)) (hd : preserved R (data D)) :
    bmResponse (data G) = bmResponse (data D) ↔
    ∀ s n, bmQuery (data G) ((P s).block n 0) = bmQuery (data D) ((P s).block n 0) := by
  refine ⟨fun h s n => values G D h ((P s).strict n 0),?_⟩
  intro h
  funext t
  ext s
  rw [(P s).read _ hg (positive G),(P s).read _ hd (positive D)]
  simp only [h]

variable [FiniteDimensional ℝ X] [DecidableEq I]
theorem contacts (G : Region S A) (D : Region S B)
    (hg : preserved R (data G)) (hd : preserved R (data D))
    (hr : ∀ s, R s s)
    (same : ∀ s n, bmQuery (data G) ((P s).block n 0) = bmQuery (data D) ((P s).block n 0))
    (att : ∀ s n v, (bmWinners (data G) ((P s).block n v)).Nonempty ↔
      (bmWinners (data D) ((P s).block n v)).Nonempty) :
    touch (data G) = touch (data D) := by
  have h := (read_all P G D hg hd).mpr same
  funext s
  apply propext
  constructor
  · intro ht
    obtain ⟨n,v,ha,hb⟩ := (P s).separate _ hg _ hd (positive G) (positive D) h (hr s) ht
    exact hb (values G D h ((P s).strict n v)) ((att s n v).mp ha)
  · intro ht
    obtain ⟨n,v,ha,hb⟩ := (P s).separate _ hd _ hg (positive D) (positive G) h.symm (hr s) ht
    exact hb (values D G h.symm ((P s).strict n v)) ((att s n v).mpr ha)
end OSG.Exposure
