import ObsGeom.BoundaryContact
import OSGPath.Boundary
import OSGFull.Velocity
open Set Filter ObsGeom
open scoped Topology ENNReal
noncomputable section
namespace OSG.Contact
variable {S U : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {X Y : Type}

def smooth (s : S) (q : S → ℝ) := ContDiffAt ℝ 2 q s
def touch (A : S → X → ℝ → Prop) := bcTouch smooth A
def forget (A : S × U → X → ℝ → Prop) (s : S) (w : U × X) := A (s,w.1) w.2

/-- Strict cuts of the regularized value. This also covers empty fibres. -/
def atValue (A : S → X → ℝ → Prop) (s : S) (a : ℝ) :=
  ∀ b, s ∈ boLower (boSub A) b ↔ a < b

def support (A : S → X → ℝ → Prop) (s : S) :=
  ∃ q : S → ℝ, smooth s q ∧ atValue A s (q s) ∧
    ∀ᶠ y in 𝓝 s, y ∉ boLower (boSub A) (q y)

structure Region (S X : Type) [NormedAddCommGroup S] [NormedSpace ℝ S] where
  legal : X → Set S
  cost : X → S → ℝ
  openDomain : ∀ x, IsOpen (legal x)
  regular : ∀ x s, s ∈ legal x → ContDiffAt ℝ 2 (cost x) s
  nonneg : ∀ x s, s ∈ legal x → 0 ≤ cost x s

def data (A : Region S X) (s : S) (x : X) (a : ℝ) :=
  s ∈ A.legal x ∧ A.cost x s = a

theorem extension (A : Region S X) : bcExtend smooth (data A) := by
  rintro s x a ⟨hx,he⟩
  exact ⟨A.cost x,A.legal x,A.regular x s hx,A.openDomain x,hx,he,fun y hy => ⟨x,hy,rfl⟩⟩

theorem union (A : Region S X) (B : Region S Y) (s : S) :
    touch (bcProd (data A) (data B)) s ↔ touch (data A) s ∧ touch (data B) s :=
  bc_touch_prod smooth (fun _ _ _ h g => ContDiffAt.add h g)
    (fun _ _ _ h g => ContDiffAt.sub h g) _ _ (extension A) (extension B) s

omit [NormedSpace ℝ S] in
theorem attained_le {A : S → X → ℝ → Prop} {s : S} {x : X} {a b : ℝ}
    (ha : A s x a) (hb : a < b) : s ∈ boLower (boSub A) b := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  exact ⟨c,hc',subset_closure (show s ∈ boSub A c from ⟨x,a,ha,hc⟩)⟩

omit [NormedSpace ℝ S] in
theorem support_below {A : S → X → ℝ → Prop} {s : S} {q : S → ℝ}
    (hc : ContinuousAt q s) (hl : ∀ᶠ y in 𝓝 s, ∀ w a, A y w a → q y ≤ a) :
    s ∉ boLower (boSub A) (q s) := by
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hl
  refine bc_touch_lower A ho hv (fun y hy => hV hy) ?_
  intro b hb
  obtain ⟨W,hW,ho',hw⟩ := mem_nhds_iff.mp (hc.eventually (lt_mem_nhds hb))
  exact ⟨W,ho',hw,fun y hy => hW hy⟩

omit [NormedSpace ℝ S] in
theorem unique_value {A : S → X → ℝ → Prop} {s : S} {a b : ℝ}
    (ha : atValue A s a) (hb : atValue A s b) : a = b := by
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl a) ((ha a).mp ((hb a).mpr h)))
    (le_of_not_gt fun h => (lt_irrefl b) ((hb b).mp ((ha b).mpr h)))

theorem contact_value (A : S → X → ℝ → Prop) (s : S) :
    touch A s ↔ support A s ∧ ∃ x a, A s x a ∧ atValue A s a := by
  constructor
  · rintro ⟨x,q,V,hq,ho,hv,hx,hl⟩
    have hc := (show ContDiffAt ℝ 2 q s from hq).eventually (by norm_num)
    have h : ∀ᶠ y in 𝓝 s, y ∉ boLower (boSub A) (q y) := by
      filter_upwards [hc,ho.mem_nhds hv] with y hy hy'
      apply support_below hy.continuousAt
      filter_upwards [ho.mem_nhds hy'] with z hz
      exact hl z hz
    have ht : atValue A s (q s) := by
      intro b
      refine ⟨?_,attained_le hx⟩
      rintro ⟨u,hu,hu'⟩
      by_contra! he
      exact h.self_of_nhds ⟨u,hu.trans_le he,hu'⟩
    exact ⟨⟨q,hq,ht,h⟩,x,q s,hx,ht⟩
  · rintro ⟨⟨q,hq,he,hl⟩,x,a,hx,ha⟩
    obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hl
    refine ⟨x,q,V,hq,ho,hv,by rwa [unique_value he ha],?_⟩
    exact fun y hy w b hb => le_of_not_gt fun h => hV hy (attained_le hb h)

theorem hidden (A : S × U → X → ℝ → Prop) (s : S) :
    touch (forget A) s ↔ support (forget A) s ∧
      ∃ u a, touch A (s,u) ∧ atValue A (s,u) a ∧ atValue (forget A) s a := by
  constructor
  · intro ht
    have hs := ((contact_value _ _).mp ht).1
    rcases ht with ⟨⟨u,x⟩,q,V,hq,ho,hv,hx,hl⟩
    have h : touch A (s,u) := by
      refine ⟨x,q ∘ Prod.fst,Prod.fst ⁻¹' V,?_,ho.preimage continuous_fst,hv,hx,?_⟩
      · exact (show ContDiffAt ℝ 2 q s from hq).comp (s,u) contDiffAt_fst
      · exact fun y hy w a ha => hl y.1 hy (y.2,w) a ha
    have here : atValue (forget A) s (q s) := by
      obtain ⟨w,a,ha,he⟩ := ((contact_value _ _).mp
        (show touch (forget A) s from ⟨(u,x),q,V,hq,ho,hv,hx,hl⟩)).2
      have h1 := hl s hv w a ha
      have h2 : a ≤ q s := le_of_not_gt fun h' =>
        (lt_irrefl a) ((he _).mp (attained_le (A := forget A) (x := (u,x)) hx h'))
      rwa [le_antisymm h1 h2]
    obtain ⟨z,a,hz,he⟩ := ((contact_value _ _).mp h).2
    have h1 := hl s hv (u,z) a hz
    have h2 : a ≤ q s := le_of_not_gt fun h' =>
      (lt_irrefl a) ((he _).mp (attained_le (A := A) (x := x) (s := (s,u)) hx h'))
    exact ⟨hs,u,a,h,he,(le_antisymm h1 h2) ▸ here⟩
  · rintro ⟨hs,u,a,ht,ha,hv⟩
    obtain ⟨x,b,hx,hb⟩ := ((contact_value _ _).mp ht).2
    exact (contact_value _ _).mpr ⟨hs,(u,x),b,hx,(unique_value ha hb) ▸ hv⟩

theorem winners (A : Region S X) (B : Region S Y) (s : S) (D : ℝ)
    (hd : ∀ y w c, bcProd (data A) (data B) y w c → D ≤ c) :
    (∃ w, bcProd (data A) (data B) s w D) ↔
      touch (data A) s ∧ touch (data B) s ∧
      ∃ a b, atValue (data A) s a ∧ atValue (data B) s b ∧ a+b = D := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨h1,h2⟩ := (union A B s).mp (bc_win_touch smooth (fun _ _ => contDiffAt_const)
      _ s w D hw hd)
    obtain ⟨x,a,ha,he⟩ := ((contact_value _ _).mp h1).2
    obtain ⟨y,b,hb,hf⟩ := ((contact_value _ _).mp h2).2
    refine ⟨h1,h2,a,b,he,hf,le_antisymm ?_ (hd s (x,y) _ ⟨a,b,ha,hb,rfl⟩)⟩
    obtain ⟨c,d,hc,hd',rfl⟩ := hw
    exact add_le_add (le_of_not_gt fun h => (lt_irrefl a) ((he a).mp (attained_le hc h)))
      (le_of_not_gt fun h => (lt_irrefl b) ((hf b).mp (attained_le hd' h)))
  · rintro ⟨h1,h2,a,b,he,hf,rfl⟩
    obtain ⟨x,c,ha,hc⟩ := ((contact_value _ _).mp h1).2
    obtain ⟨y,d,hb,hd'⟩ := ((contact_value _ _).mp h2).2
    exact ⟨(x,y),c,d,ha,hb,congrArg₂ (·+·) (unique_value hc he) (unique_value hd' hf)⟩
end OSG.Contact
