import OSGFull.LiftBoundGrid
open Set
noncomputable section
namespace OSG.LiftBound
abbrev Family := Time → ℝ → ℝ
def nodes (f : Family) (t : Time) :=
  {x | x ∈ box ∧ (x=0 ∨ x=1 ∨ f t x=0)}
def SmoothFamily (f : Family) := Continuous (fun w : Time × ℝ => f w.1 w.2)
def Splits (f : Family) (b : Time → Set ℝ) :=
  ∀ t, ∀ x ∈ box, ∀ y ∈ box, x < y → f t x = f t y → ∃ z ∈ b t, x < z ∧ z < y
def Respects (f : Family) (b : Time → Set ℝ) :=
  ∀ x, Section b x → Flat (fun t => f t (x t))

variable {f : Family} {b : Time → Set ℝ}

theorem SmoothFamily.at_curve (h : SmoothFamily f) {x : Curve} (hx : Continuous x) :
    Continuous (fun t => f t (x t)) := h.comp (continuous_id.prodMk hx)

theorem SmoothFamily.at_time (h : SmoothFamily f) (s : Time) : Continuous (f s) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem root_in_gap (g : Grid b) (hc : SmoothFamily f) (hd : Splits f b)
    (hf : Respects f b) (t : Time) (a : ℝ) (ha : a ∈ box) (he : f t a=0) (hn : a ∉ b t) :
    ∃ z : Curve, Continuous z ∧ z t=a ∧ ∀ s, z s ∈ box ∧ f s (z s)=0 ∧ z s ∉ b s := by
  obtain ⟨x,y,hx,hy,h₁,h₂,hg⟩ := g.gap t a ha hn
  have hl (s) := g.lt hx hy (h₁.trans h₂) s
  have hb (s) : Icc (x s) (y s) ⊆ box :=
    Icc_subset_Icc (g.bound s (hx.2 s)).1 (g.bound s (hy.2 s)).2
  have inj (s) : InjOn (f s) (Icc (x s) (y s)) := by
    have no : ∀ u ∈ Icc (x s) (y s), ∀ v ∈ Icc (x s) (y s), u < v → f s u ≠ f s v := by
      intro u hu v hv h e
      obtain ⟨w,hw,hw₁,hw₂⟩ := hd s _ (hb s hu) _ (hb s hv) h e
      exact hg s w hw ⟨hu.1.trans_lt hw₁,hw₂.trans_le hv.2⟩
    intro u hu v hv e
    exact le_antisymm (le_of_not_gt fun h => no v hv u hu h e.symm)
      (le_of_not_gt fun h => no u hu v hv h e)
  have hm : a ∈ Icc (x t) (y t) := ⟨h₁.le,h₂.le⟩
  have hx' : f t (x t) ≠ 0 := fun e =>
    h₁.ne (inj t (left_mem_Icc.mpr (hl t).le) hm (e.trans he.symm))
  have hy' : f t (y t) ≠ 0 := fun e =>
    h₂.ne (inj t hm (right_mem_Icc.mpr (hl t).le) (he.trans e.symm))
  have exist (s) : ∃ z ∈ Icc (x s) (y s), f s z=0 := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (hl t).le
      (hc.at_time t).continuousOn (inj t) with h|h
    · have l := (hf x hx).lt (hc.at_curve hx.1) t s
        ((h (left_mem_Icc.mpr (hl t).le) hm h₁).trans_eq he)
      have r := (hf y hy).pos (hc.at_curve hy.1) t s
        (he.symm.trans_lt (h hm (right_mem_Icc.mpr (hl t).le) h₂))
      exact intermediate_value_Icc (hl s).le (hc.at_time s).continuousOn ⟨l.le,r.le⟩
    · have r := (hf x hx).pos (hc.at_curve hx.1) t s
        (he.symm.trans_lt (h (left_mem_Icc.mpr (hl t).le) hm h₁))
      have l := (hf y hy).lt (hc.at_curve hy.1) t s
        ((h hm (right_mem_Icc.mpr (hl t).le) h₂).trans_eq he)
      exact intermediate_value_Icc' (hl s).le (hc.at_time s).continuousOn ⟨l.le,r.le⟩
  choose z hz hz' using exist
  refine ⟨z,?_,inj t (hz t) hm ((hz' t).trans he.symm),fun s =>
    ⟨hb s (hz s),hz' s,fun h => hg s _ h ?_⟩⟩
  · apply continuous_unique (fun s w => w ∈ Icc (x s) (y s) ∧ f s w=0) _ z
      (fun s => hb s (hz s))
    · intro s w _
      exact ⟨fun h => inj s h.1 (hz s) (h.2.trans (hz' s).symm),
        by rintro rfl;exact ⟨hz s,hz' s⟩⟩
    · have h₀ : Continuous (fun w : Time × Time => (w.2:ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      exact ((isClosed_le (hx.1.comp continuous_fst) h₀).inter
        (isClosed_le h₀ (hy.1.comp continuous_fst))).inter
        (isClosed_eq (hc.comp (continuous_fst.prodMk h₀)) continuous_const)
  · exact ⟨lt_of_le_of_ne (hz s).1 (fun e => hx' (hf x hx s t (by dsimp only;rw [e,hz']))),
      lt_of_le_of_ne (hz s).2 (fun e => hy' (hf y hy s t (by dsimp only;rw [← e,hz'])))⟩

theorem roots_grid (g : Grid b) (hc : SmoothFamily f) (hd : Splits f b)
    (hf : Respects f b) (hfin : ∀ t, (nodes f t).Finite) : Grid (nodes f) := by
  let G := {x | Section (nodes f) x ∧ (Section b x ∨ ∀ t, x t ∉ b t)}
  have zero (t) : 0 ∈ nodes f t := ⟨⟨le_rfl,zero_le_one⟩,Or.inl rfl⟩
  have one (t) : 1 ∈ nodes f t := ⟨⟨zero_le_one,le_rfl⟩,Or.inr (Or.inl rfl)⟩
  have lift : ∀ t a, a ∈ nodes f t → ∃ x ∈ G, x t = a := by
    rintro t a ⟨ha,h⟩
    rcases h with rfl|rfl|he
    · exact ⟨fun _ => 0,⟨⟨continuous_const,zero⟩,Or.inl ⟨continuous_const,g.zero⟩⟩,rfl⟩
    · exact ⟨fun _ => 1,⟨⟨continuous_const,one⟩,Or.inl ⟨continuous_const,g.one⟩⟩,rfl⟩
    by_cases h : a ∈ b t
    · obtain ⟨x,hx,rfl⟩ := g.lift t a h
      exact ⟨x,⟨⟨hx.1,fun s => ⟨g.bound _ (hx.2 s),Or.inr (Or.inr (hf x hx t s he))⟩⟩,
        Or.inl hx⟩,rfl⟩
    obtain ⟨x,hx,hxt,hs⟩ := root_in_gap g hc hd hf t a ha he h
    exact ⟨x,⟨⟨hx,fun s => ⟨(hs s).1,Or.inr (Or.inr (hs s).2.1)⟩⟩,
      Or.inr (fun s => (hs s).2.2)⟩,hxt⟩
  have no (x y : Curve) (hx : Section (nodes f) x) (hy : Section (nodes f) y)
      (hn : ∀ t, x t ∉ b t) (hm : ∀ t, y t ∉ b t)
      (t : Time) (e : x t = y t) (s : Time) : ¬ x s < y s := by
    intro h
    have root (a) (ha : a ∈ nodes f s) (hb : a ∉ b s) : f s a=0 := by
      rcases ha.2 with rfl|rfl|he
      · exact False.elim (hb (g.zero s))
      · exact False.elim (hb (g.one s))
      · exact he
    obtain ⟨z,hz,h₁,h₂⟩ := hd s _ (hx.2 s).1 _ (hy.2 s).1 h
      ((root _ (hx.2 s) (hn s)).trans (root _ (hy.2 s) (hm s)).symm)
    obtain ⟨w,hw,rfl⟩ := g.lift s z hz
    have l := lt_of_disjoint hx.1 hw.1 (fun v eq => hn v (eq.symm ▸ hw.2 v)) s t h₁
    have r := lt_of_disjoint hw.1 hy.1 (fun v eq => hm v (eq ▸ hw.2 v)) s t h₂
    exact (l.trans r).ne e
  have sep : ∀ x ∈ G, ∀ y ∈ G, ∀ t, x t = y t → x=y := by
    rintro x ⟨hx,h⟩ y ⟨hy,h'⟩ t e
    rcases h with h|h <;> rcases h' with h'|h'
    · exact g.rigid h h' e
    · exact False.elim (h' t (e ▸ h.2 t))
    · exact False.elim (h t (e.symm ▸ h'.2 t))
    · exact funext fun s => le_antisymm (le_of_not_gt (no y x hy hx h' h t e.symm s))
        (le_of_not_gt (no x y hx hy h h' t e s))
  have mem := @rigid_of_cover _ hfin G (fun _ h => h.1) sep lift
  refine ⟨hfin,fun _ _ h => h.1,zero,one,?_,fun {x y} hx hy {t} =>
    sep x (mem hx) y (mem hy) t⟩
  intro t a h
  obtain ⟨x,hx,e⟩ := lift t a h
  exact ⟨x,hx.1,e⟩

end OSG.LiftBound
