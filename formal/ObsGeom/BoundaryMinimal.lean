import ObsGeom.BoundaryContact

noncomputable section
namespace ObsGeom
open Set
variable {S X Y Z C : Type*} [TopologicalSpace S]

def bmQuery (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop) (t : ℝ) : Prop :=
  (boSub (bcProd A B) t).Nonempty

def bmResponse (A : S → X → ℝ → Prop) (a : ℝ) := boLower (boSub A) a

omit [TopologicalSpace S] in
theorem bm_strict (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop) (t : ℝ) :
    bmQuery A B t ↔ ∃ a b, a+b < t ∧ (boSub A a ∩ boSub B b).Nonempty := by
  constructor
  · rintro ⟨s,w,d,⟨u,v,hu,hv,rfl⟩,h⟩
    let e := (t-u-v)/3
    exact ⟨u+e,v+e,by dsimp [e]; linarith,
      s,⟨w.1,u,hu,by dsimp [e]; linarith⟩,⟨w.2,v,hv,by dsimp [e]; linarith⟩⟩
  · rintro ⟨a,b,h,s,⟨x,u,hx,hu⟩,⟨y,v,hy,hv⟩⟩
    exact ⟨s,(x,y),u+v,⟨u,v,hx,hy,rfl⟩,by linarith⟩

/-- A common library of attachments. Each attachment is indexed by C.
    The private coordinates of all attachments may be encoded in one type Z. -/
def bmTests (A : S → X → ℝ → Prop) (B : C → S → Z → ℝ → Prop)
    (P : S → ℕ → C) : Prop :=
  ∀ s t, s ∈ bmResponse A t ↔ ∃ b, b < t ∧ ∀ m, bmQuery A (B (P s m)) b

theorem bm_from_probes (A : S → X → ℝ → Prop) (B : C → S → Z → ℝ → Prop)
    (P : S → ℕ → C) (ho : ∀ c t, IsOpen (boSub (B c) t))
    (hn : ∀ c s x a, B c s x a → 0 ≤ a) (ha : ∀ s x a, A s x a → 0 ≤ a)
    (hz : ∀ s m, ∃ w, B (P s m) s w 0)
    (hf : ∀ s, ∀ U : Set S, IsOpen U → s ∈ U → ∀ b : ℝ, ∃ m : ℕ,
      ∀ y ∈ boSub (B (P s m)) b, ∃ z ∈ U, ∀ a, y ∈ boSub A a → z ∈ boSub A a) :
    bmTests A B P := by
  intro s t
  simp only [bm_strict]
  refine bo_probes A s (fun m e => boSub (B (P s m)) e) ?_ (hf s) ?_ ha ?_ t
  · intro m e he
    obtain ⟨w,hw⟩ := hz s m
    exact ⟨ho _ _,w,0,hw,he⟩
  · rintro m e y ⟨x,c,hx,hc⟩
    exact (hn _ _ _ _ hx).trans_lt hc
  · rintro m a b h y ⟨x,d,hx,hd⟩
    exact ⟨x,d,hx,hd.trans h⟩

theorem bm_minimal (A : S → X → ℝ → Prop) (D : S → Y → ℝ → Prop)
    (B : C → S → Z → ℝ → Prop) (P : S → ℕ → C)
    (ha : ∀ t, IsOpen (boSub A t)) (hd : ∀ t, IsOpen (boSub D t))
    (hb : ∀ c t, IsOpen (boSub (B c) t)) (pa : bmTests A B P) (pd : bmTests D B P) :
    bmResponse A = bmResponse D ↔ ∀ c t, bmQuery A (B c) t ↔ bmQuery D (B c) t := by
  constructor
  · intro h c t
    have h' : ∀ a, boLower (boSub A) a = boLower (boSub D) a := fun a => congrFun h a
    unfold bmQuery
    rw [bo_merge A (B c) ha (hb c),bo_merge D (B c) hd (hb c)]
    simp only [h']
  · intro h
    funext t
    ext s
    rw [pa s t,pd s t]
    simp only [h]

/-- The boundary winner set determined by the threshold response and contact.
    Use the following abstract result when the exposure lemma is available. -/
def bmWinners (A : S → X → ℝ → Prop) (B : S → Z → ℝ → Prop) : Set S :=
  {s | ∃ w d, bcProd A B s w d ∧ ∀ u v e, bcProd A B u v e → d ≤ e}

omit [TopologicalSpace S] in
theorem bm_exist_distinguish (A : S → X → ℝ → Prop) (D : S → Y → ℝ → Prop)
    (B : C → S → Z → ℝ → Prop) (T U : Set S)
    (ha : ∀ c, bmWinners A (B c) ⊆ T) (hd : ∀ c, bmWinners D (B c) ⊆ U)
    (pa : ∀ s ∈ T, ∃ c, (bmWinners A (B c)).Nonempty ∧
      ((bmWinners D (B c)).Nonempty → s ∈ bmWinners D (B c)))
    (pd : ∀ s ∈ U, ∃ c, (bmWinners D (B c)).Nonempty ∧
      ((bmWinners A (B c)).Nonempty → s ∈ bmWinners A (B c)))
    (same : ∀ c, (bmWinners A (B c)).Nonempty ↔ (bmWinners D (B c)).Nonempty) :
    T = U := by
  ext s
  constructor
  · intro hs
    obtain ⟨c,h,g⟩ := pa s hs
    exact hd c (g ((same c).mp h))
  · intro hs
    obtain ⟨c,h,g⟩ := pd s hs
    exact ha c (g ((same c).mpr h))

end ObsGeom
