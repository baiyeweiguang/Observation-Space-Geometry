import OSGFull.LiftBoundSupport
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
open Set
noncomputable section
namespace OSG.LiftBound
abbrev box := Icc (0:ℝ) 1
abbrev Time := ↥box
abbrev Curve := Time → ℝ

def Flat (x : Curve) := ∀ t s, x t = 0 → x s = 0

theorem Flat.lt {x : Curve} (h : Flat x) (hc : Continuous x) (t s : Time) (hx : x t < 0) :
    x s < 0 := by
  by_contra! hn
  obtain ⟨w,hw⟩ := intermediate_value_univ t s hc (show (0:ℝ) ∈ Icc (x t) (x s) from ⟨hx.le,hn⟩)
  exact hx.ne (h w t hw)

theorem lt_of_disjoint {x y : Curve} (hx : Continuous x) (hy : Continuous y)
    (hn : ∀ t, x t ≠ y t) (t s : Time) (he : x t < y t) : x s < y s := by
  have hf : Flat (x-y) := fun w _ hw => False.elim (hn w (sub_eq_zero.mp hw))
  exact sub_neg.mp (hf.lt (hx.sub hy) t s (sub_neg.mpr he))

def Section (b : Time → Set ℝ) (x : Curve) := Continuous x ∧ ∀ t, x t ∈ b t

structure Grid (b : Time → Set ℝ) : Prop where
  finite : ∀ t, (b t).Finite
  bound : ∀ t, b t ⊆ box
  zero : ∀ t, 0 ∈ b t
  one : ∀ t, 1 ∈ b t
  lift : ∀ (t : Time) (a : ℝ), a ∈ b t → ∃ x, Section b x ∧ x t=a
  rigid : ∀ {x y}, Section b x → Section b y → ∀ {t}, x t = y t → x = y

variable {b : Time → Set ℝ}
theorem rigid_of_cover (hf : ∀ t, (b t).Finite) (G : Set Curve)
    (hs : ∀ x ∈ G, Section b x)
    (hsep : ∀ x ∈ G, ∀ y ∈ G, ∀ t, x t = y t → x = y)
    (hc : ∀ t a, a ∈ b t → ∃ x ∈ G, x t = a) {x : Curve} (hx : Section b x) :
    x ∈ G := by
  let u : Time := ⟨0,le_rfl,zero_le_one⟩
  have hfin : G.Finite := Set.Finite.of_injOn (f := fun x : Curve => x u)
    (fun y hy => (hs y hy).2 u) (fun y hy z hz => hsep y hy z hz u) (hf u)
  obtain ⟨y,hy,he⟩ := hc u _ (hx.2 u)
  let A := {t | x t = y t}
  have ha : Aᶜ = ⋃ z ∈ G \ {y}, {t | x t = z t} := by
    ext t
    simp only [A,mem_compl_iff,mem_setOf_eq,mem_iUnion,mem_diff,mem_singleton_iff]
    constructor
    · intro hn
      obtain ⟨z,hz,hez⟩ := hc t _ (hx.2 t)
      exact ⟨z,⟨hz,fun e => hn (hez.symm.trans (congrFun e t))⟩,hez.symm⟩
    · rintro ⟨z,⟨hz,hn⟩,he'⟩ e
      exact hn (hsep z hz y hy t (he'.symm.trans e))
  have hcl : IsClopen A := by
    refine ⟨isClosed_eq hx.1 (hs y hy).1,isClosed_compl_iff.mp ?_⟩
    rw [ha]
    exact hfin.diff.isClosed_biUnion fun z hz => isClosed_eq hx.1 (hs z hz.1).1
  have hall := (isClopen_iff.mp hcl).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨u,he.symm⟩)
  have : x = y := funext (fun t => show t ∈ A from hall.symm ▸ mem_univ t)
  exact this.symm ▸ hy

theorem Grid.lt {x y : Curve} (g : Grid b) (hx : Section b x) (hy : Section b y)
    {t : Time} (h : x t < y t) (s : Time) : x s < y s :=
  lt_of_disjoint hx.1 hy.1 (fun _ e => h.ne (congrFun (g.rigid hx hy e) t)) t s h

theorem Grid.gap (g : Grid b) (t : Time) (a : ℝ) (ha : a ∈ box) (hn : a ∉ b t) :
    ∃ x y, Section b x ∧ Section b y ∧ x t < a ∧ a < y t ∧
      ∀ s, ∀ c ∈ b s, c ∉ Ioo (x s) (y s) := by
  obtain ⟨l,⟨hl,hl'⟩,hmax⟩ := ((g.finite t).inter_of_left (Iic a)).isCompact.exists_isMaxOn
    ⟨0,g.zero t,ha.1⟩ continuousOn_id
  obtain ⟨r,⟨hr,hr'⟩,hmin⟩ := ((g.finite t).inter_of_left (Ici a)).isCompact.exists_isMinOn
    ⟨1,g.one t,ha.2⟩ continuousOn_id
  obtain ⟨x,hx,rfl⟩ := g.lift t l hl
  obtain ⟨y,hy,rfl⟩ := g.lift t r hr
  refine ⟨x,y,hx,hy,lt_of_le_of_ne hl' (by rintro rfl;contradiction),
    lt_of_le_of_ne hr' (by rintro rfl;contradiction),?_⟩
  rintro s c hc ⟨h₁,h₂⟩
  obtain ⟨z,hz,rfl⟩ := g.lift s c hc
  rcases le_total (z t) a with h|h
  · exact (g.lt hx hz h₁ t).not_ge (hmax ⟨hz.2 t,h⟩)
  · exact (g.lt hz hy h₂ t).not_ge (hmin ⟨hz.2 t,h⟩)

theorem Grid.arbitrary (g : Grid b) (t : Time) (a : ℝ) (ha : a ∈ box) :
    ∃ x : Curve, Continuous x ∧ (∀ s, x s ∈ box) ∧ x t = a ∧
      (Section b x ∨ ∀ s, x s ∉ b s) := by
  by_cases h : a ∈ b t
  · obtain ⟨x,hx,rfl⟩ := g.lift t a h
    exact ⟨x,hx.1,fun s => g.bound s (hx.2 s),rfl,Or.inl hx⟩
  obtain ⟨x,y,hx,hy,h₁,h₂,hg⟩ := g.gap t a ha h
  let k := (a-x t)/(y t-x t)
  have hk : 0 < k := div_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))
  have hk' : k < 1 := (div_lt_one (sub_pos.mpr (h₁.trans h₂))).mpr (by linarith)
  let z := fun s => x s + k * (y s - x s)
  have hz (s) : z s ∈ Ioo (x s) (y s) := by
    have hxy := g.lt hx hy (h₁.trans h₂) s
    unfold z
    constructor <;> nlinarith
  refine ⟨z,hx.1.add (continuous_const.mul (hy.1.sub hx.1)),fun s =>
    ⟨(g.bound _ (hx.2 s)).1.trans (hz s).1.le,(hz s).2.le.trans (g.bound _ (hy.2 s)).2⟩,
    ?_,Or.inr fun s h' => hg s _ h' (hz s)⟩
  unfold z k
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (h₁.trans h₂).ne')]
  ring

theorem Flat.pos {x : Curve} (h : Flat x) (hc : Continuous x) (t s : Time) (hx : 0 < x t) :
    0 < x s :=
  lt_of_disjoint continuous_const hc (fun w he => hx.ne' (h w t he.symm)) t s hx

theorem continuous_unique (P : Time → ℝ → Prop)
    (hc : IsClosed {w : Time × Time | P w.1 w.2})
    (x : Curve) (hb : ∀ t, x t ∈ box)
    (hu : ∀ t z, z ∈ box → (P t z ↔ z = x t)) : Continuous x := by
  rw [continuous_iff_isClosed]
  intro S hS
  have e : x ⁻¹' S = Prod.fst '' ({w : Time × Time | P w.1 w.2} ∩
      {w : Time × Time | (w.2:ℝ) ∈ S}) := by
    ext t
    constructor
    · intro h
      exact ⟨(t,⟨x t,hb t⟩),⟨(hu t _ (hb t)).mpr rfl,h⟩,rfl⟩
    · rintro ⟨⟨t,z⟩,⟨h,h'⟩,rfl⟩
      exact (show x t ∈ S by rw [← (hu t z z.property).mp h];exact h')
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hc.inter (hS.preimage
    (continuous_subtype_val.comp continuous_snd)))

end OSG.LiftBound
