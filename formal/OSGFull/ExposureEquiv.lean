import OSGFull.ExposureForce
noncomputable section
open Filter Set ObsGeom OSG.Contact OSG.Probe
open scoped Topology
namespace OSG.Exposure
variable {C P A B Z : Type} [Fintype C] [Fintype P]
    {G : Region (Boundary C P) A} {D : Region (Boundary C P) B}

def sameContact (G : Boundary C P → A → ℝ → Prop) (D : Boundary C P → B → ℝ → Prop) :=
  ∀ s, Calibrated s → (touch G s ↔ touch D s)

theorem transfer (g : Physical (data G)) (d : Physical (data D))
    (h : coincides (data G) (data D)) (ht : sameContact (data G) (data D))
    (F : Region (Boundary C P) Z) (f : Physical (data F)) (s : Boundary C P)
    (hs : Calibrated s) (hw : s ∈ bmWinners (data G) (data F)) :
    s ∈ bmWinners (data D) (data F) := by
  obtain ⟨w,c,hw,hb⟩ := hw
  have he := equivalent g d h (data F) (fun u z b hz hu =>
    f.transport _ _ (normal hu) z b hz) (open_cost F)
  have hl : ∀ u y a, bcProd (data D) (data F) u y a → c ≤ a := by
    intro u y a ha
    by_contra! hc
    have hq : bmQuery (data D) (data F) c := ⟨u,y,a,ha,hc⟩
    rw [← he] at hq
    obtain ⟨t,z,b,hz,hb'⟩ := hq
    exact (hb _ _ _ hz).not_gt hb'
  obtain ⟨tg,tf,a,b,hg,hf,heq⟩ := (winners G F s c hb).mp ⟨w,hw⟩
  have hd : atValue (data D) s a := fun r => (h s hs r).symm.trans (hg r)
  obtain ⟨w',hw'⟩ := (winners D F s c hl).mpr ⟨(ht _ hs).mp tg,tf,a,b,hd,hf,heq⟩
  exact ⟨w',c,hw',hl⟩

theorem normalize_winner (g : Physical (data G)) (F : Region (Boundary C P) Z)
    (f : Physical (data F)) (hw : (bmWinners (data G) (data F)).Nonempty) :
    ∃ s, Calibrated s ∧ s ∈ bmWinners (data G) (data F) := by
  obtain ⟨u,z,c,⟨a,b,hg,hf,rfl⟩,hb⟩ := hw
  have hu := g.chart u _ _ hg
  obtain ⟨x,hx⟩ := g.transport _ _ (normal hu) _ _ hg
  obtain ⟨y,hy⟩ := f.transport _ _ (normal hu) _ _ hf
  exact ⟨_,hu.calibrated,(x,y),a+b,⟨a,b,hx,hy,rfl⟩,hb⟩

theorem determined (g : Physical (data G)) (d : Physical (data D))
    (h : coincides (data G) (data D)) (ht : sameContact (data G) (data D))
    (F : Region (Boundary C P) Z) (f : Physical (data F)) :
    bmQuery (data G) (data F) = bmQuery (data D) (data F) ∧
      ((bmWinners (data G) (data F)).Nonempty ↔ (bmWinners (data D) (data F)).Nonempty) ∧
      ∀ s, Calibrated s → (s ∈ bmWinners (data G) (data F) ↔ s ∈ bmWinners (data D) (data F)) := by
  have he := equivalent g d h (data F) (fun u z b hz hu =>
    f.transport _ _ (normal hu) z b hz) (open_cost F)
  have hw (s) (hs : Calibrated s) :
      s ∈ bmWinners (data G) (data F) ↔ s ∈ bmWinners (data D) (data F) :=
    ⟨transfer g d h ht F f s hs,
      transfer d g h.symm (fun t h' => (ht t h').symm) F f s hs⟩
  refine ⟨he,⟨fun a => ?_,fun a => ?_⟩,hw⟩
  · obtain ⟨s,hs,h'⟩ := normalize_winner g F f a
    exact ⟨s,(hw s hs).mp h'⟩
  · obtain ⟨s,hs,h'⟩ := normalize_winner d F f a
    exact ⟨s,(hw s hs).mpr h'⟩

end OSG.Exposure
