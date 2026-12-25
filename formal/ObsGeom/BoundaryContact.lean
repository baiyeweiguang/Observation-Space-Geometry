import ObsGeom.BoundaryOpen
import Mathlib.Tactic.Ring

/-! Contact is expressed using a class of germs closed under + and -.
    In a smooth chart, use germs of C² functions. -/
noncomputable section
namespace ObsGeom
open Set
variable {S X Y : Type*} [TopologicalSpace S]

def bcTouch (G : S → (S → ℝ) → Prop) (A : S → X → ℝ → Prop) (s : S) : Prop :=
  ∃ (x : X) (q : S → ℝ) (U : Set S), G s q ∧ IsOpen U ∧ s ∈ U ∧
    A s x (q s) ∧ ∀ y ∈ U, ∀ w a, A y w a → q y ≤ a

def bcExtend (G : S → (S → ℝ) → Prop) (A : S → X → ℝ → Prop) : Prop :=
  ∀ s x a, A s x a → ∃ (f : S → ℝ) (U : Set S),
    G s f ∧ IsOpen U ∧ s ∈ U ∧ f s = a ∧ ∀ y ∈ U, ∃ w, A y w (f y)

theorem bc_touch_prod (G : S → (S → ℝ) → Prop)
    (hp : ∀ s f g, G s f → G s g → G s (fun y => f y + g y))
    (hm : ∀ s f g, G s f → G s g → G s (fun y => f y - g y))
    (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop)
    (hA : bcExtend G A) (hB : bcExtend G B) (s : S) :
    bcTouch G (bcProd A B) s ↔ bcTouch G A s ∧ bcTouch G B s := by
  constructor
  · rintro ⟨w,q,U,hq,hu,hs,⟨a,b,ha,hb,h⟩,hl⟩
    obtain ⟨f,V,hf,hv,sv,ef,fg⟩ := hA s _ _ ha
    obtain ⟨g,W,hg,hw,sw,eg,gg⟩ := hB s _ _ hb
    constructor
    · refine ⟨w.1,fun y => q y - g y,U ∩ W,hm _ _ _ hq hg,hu.inter hw,⟨hs,sw⟩,?_,?_⟩
      · change A s w.1 (q s - g s)
        rwa [show q s - g s = a by linarith]
      · rintro y ⟨hy,hy'⟩ x c hx
        obtain ⟨v,hg'⟩ := gg y hy'
        exact sub_le_iff_le_add.mpr (hl y hy (x,v) _ ⟨c,g y,hx,hg',rfl⟩)
    · refine ⟨w.2,fun y => q y - f y,U ∩ V,hm _ _ _ hq hf,hu.inter hv,⟨hs,sv⟩,?_,?_⟩
      · change B s w.2 (q s - f s)
        rwa [show q s - f s = b by linarith]
      · rintro y ⟨hy,hy'⟩ x c hx
        obtain ⟨v,hf'⟩ := fg y hy'
        have h' := hl y hy (v,x) _ ⟨f y,c,hf',hx,rfl⟩
        change q y - f y ≤ c
        linarith
  · rintro ⟨⟨x,f,U,hf,hu,su,hx,hl⟩,⟨y,g,V,hg,hv,sv,hy,hr⟩⟩
    refine ⟨(x,y),fun u => f u + g u,U ∩ V,hp _ _ _ hf hg,hu.inter hv,⟨su,sv⟩,
      ⟨f s,g s,hx,hy,rfl⟩,?_⟩
    rintro t ⟨h1,h2⟩ w a ⟨b,c,hb,hc,rfl⟩
    exact add_le_add (hl t h1 w.1 b hb) (hr t h2 w.2 c hc)

theorem bc_win_touch (G : S → (S → ℝ) → Prop) (hc : ∀ s d, G s (fun _ => d))
    (A : S → X → ℝ → Prop) (s : S) (x : X) (a : ℝ)
    (ha : A s x a) (h : ∀ y w b, A y w b → a ≤ b) : bcTouch G A s :=
  ⟨x,fun _ => a,univ,hc s a,isOpen_univ,mem_univ _,ha,fun y _ => h y⟩

theorem bc_touch_lower (A : S → X → ℝ → Prop) {s : S} {U : Set S} {q : S → ℝ}
    (hu : IsOpen U) (hs : s ∈ U) (hl : ∀ y ∈ U, ∀ w a, A y w a → q y ≤ a)
    (hg : ∀ b, b < q s → ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ ∀ y ∈ V, b < q y) :
    s ∉ boLower (boSub A) (q s) := by
  rintro ⟨b,hb,hh⟩
  obtain ⟨V,hv,sv,h⟩ := hg b hb
  obtain ⟨y,⟨uy,vy⟩,⟨w,a,ha,hab⟩⟩ := mem_closure_iff.mp hh _ (hu.inter hv) ⟨hs,sv⟩
  exact (not_lt_of_ge (hl y uy w a ha)) (hab.trans (h y vy))

/-- Scalar form of the tilted-probe estimate. t is squared chart distance. -/
theorem bc_tilt_bound {m f r d p base bias t c k l : ℝ}
    (hf : base + p - k*t ≤ f) (hr : bias + m*d - (p + l*t) ≤ r)
    (hd : c*t ≤ d) (hm : 0 ≤ m) :
    base + bias + (m*c-k-l)*t ≤ f+r := by
  linarith [mul_le_mul_of_nonneg_left hd hm]

theorem bc_tilt_forces {m f r d p base bias t c k l : ℝ}
    (hf : base + p - k*t ≤ f) (hr : bias + m*d - (p + l*t) ≤ r)
    (hd : c*t ≤ d) (hm : 0 ≤ m) (ht : 0 ≤ t) (hgap : k+l < m*c)
    (hwin : f+r ≤ base+bias) : t = 0 ∧ f+r = base+bias := by
  have h := bc_tilt_bound hf hr hd hm
  have tz : t = 0 := by
    by_contra hz
    have : 0 < (m*c-k-l)*t := mul_pos (by linarith) (lt_of_le_of_ne ht (Ne.symm hz))
    linarith
  rw [tz,mul_zero] at h
  exact ⟨tz,by linarith⟩

end ObsGeom
