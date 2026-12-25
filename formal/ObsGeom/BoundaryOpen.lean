import Mathlib.Topology.Semicontinuous
import ObsGeom.BoundaryCost

/-! Work with strict sublevels. Empty fibres are allowed. -/
noncomputable section
namespace ObsGeom
open Set
variable {S : Type*} [TopologicalSpace S]

def boReg (O : Set S) : Set S := interior (closure O)

theorem bo_reg_large {O : Set S} (ho : IsOpen O) : O ⊆ boReg O :=
  interior_maximal subset_closure ho

theorem bo_reg_closure {O : Set S} (ho : IsOpen O) :
    closure (boReg O) = closure O := by
  exact Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (bo_reg_large ho))

theorem bo_close_open {P Q : Set S} (hq : IsOpen Q) :
    (closure P ∩ Q).Nonempty ↔ (P ∩ Q).Nonempty := by
  constructor
  · rintro ⟨s,hp,hs⟩
    obtain ⟨y,hy,hp'⟩ := mem_closure_iff.mp hp Q hq hs
    exact ⟨y,hp',hy⟩
  · rintro ⟨s,hp,hs⟩
    exact ⟨s,subset_closure hp,hs⟩

theorem bo_reg_pair {P Q : Set S} (hp : IsOpen P) (hq : IsOpen Q) :
    (boReg P ∩ boReg Q).Nonempty ↔ (P ∩ Q).Nonempty := by
  constructor
  · rintro ⟨s,h,k⟩
    obtain ⟨y,hy,hq'⟩ := (bo_close_open (P := P) (Q := boReg Q)
      isOpen_interior).mp ⟨s,interior_subset h,k⟩
    obtain ⟨z,hz,hz'⟩ := (bo_close_open (P := Q) hp).mp
      ⟨y,interior_subset hq',hy⟩
    exact ⟨z,hz',hz⟩
  · rintro ⟨s,h,k⟩
    exact ⟨s,bo_reg_large hp h,bo_reg_large hq k⟩

/-- The strict sublevel of the lower regularization. -/
def boLower (O : ℝ → Set S) (a : ℝ) : Set S :=
  {s | ∃ b, b < a ∧ s ∈ closure (O b)}

theorem bo_lower_closure (O : ℝ → Set S) (h : ∀ a b, a < b → O a ⊆ O b) (a : ℝ) :
    closure (boLower O a) ⊆ closure (O a) := by
  apply closure_minimal _ isClosed_closure
  rintro s ⟨b,hb,hs⟩
  exact closure_mono (h _ _ hb) hs

def boSub {X : Type*} (A : S → X → ℝ → Prop) (a : ℝ) : Set S :=
  {s | ∃ x c, A s x c ∧ c < a}

theorem bo_sub_closure {X : Type*} (A : S → X → ℝ → Prop) (a : ℝ) :
    closure (boLower (boSub A) a) = closure (boSub A a) := by
  apply Subset.antisymm
  · refine bo_lower_closure _ ?_ a
    rintro c d h s ⟨x,e,hx,he⟩
    exact ⟨x,e,hx,he.trans h⟩
  · apply closure_mono
    rintro s ⟨x,c,hx,hc⟩
    obtain ⟨d,hd,hda⟩ := exists_between hc
    exact ⟨d,hda,subset_closure (s := boSub A d) ⟨x,c,hx,hd⟩⟩

theorem bo_merge {X Y : Type*} (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop)
    (ha : ∀ a, IsOpen (boSub A a)) (hb : ∀ b, IsOpen (boSub B b)) (t : ℝ) :
    (boSub (bcProd A B) t).Nonempty ↔ ∃ a b, a+b < t ∧
    (boReg (boLower (boSub A) a) ∩ boReg (boLower (boSub B) b)).Nonempty := by
  simp only [boReg, bo_sub_closure]
  constructor
  · rintro ⟨s,w,d,⟨u,v,hu,hv,rfl⟩,h⟩
    let e := (t-u-v)/3
    refine ⟨u+e,v+e,by dsimp [e]; linarith,(bo_reg_pair (ha _) (hb _)).mpr ?_⟩
    exact ⟨s,⟨w.1,u,hu,by dsimp [e]; linarith⟩,⟨w.2,v,hv,by dsimp [e]; linarith⟩⟩
  · rintro ⟨a,b,h,g⟩
    obtain ⟨s,⟨x,u,hx,hu⟩,⟨y,v,hy,hv⟩⟩ := (bo_reg_pair (ha a) (hb b)).mp g
    exact ⟨s,(x,y),u+v,⟨u,v,hx,hy,rfl⟩,by linarith⟩

/-- A family of genuine tests on orbits. small means the test has cost < b.
    The forcing clause permits changing the boundary by a gauge transformation. -/
theorem bo_probes {X : Type*} (A : S → X → ℝ → Prop) (s : S)
    (small : ℕ → ℝ → Set S)
    (ho : ∀ m e, 0 < e → IsOpen (small m e) ∧ s ∈ small m e)
    (hf : ∀ U : Set S, IsOpen U → s ∈ U → ∀ c : ℝ, ∃ m : ℕ,
      ∀ y ∈ small m c, ∃ z ∈ U, ∀ a, y ∈ boSub A a → z ∈ boSub A a)
    (nn : ∀ m e y, y ∈ small m e → 0 < e)
    (na : ∀ y x a, A y x a → 0 ≤ a)
    (hm : ∀ m a b, a < b → small m a ⊆ small m b) (t : ℝ) :
    s ∈ boLower (boSub A) t ↔
    ∃ b, b < t ∧ ∀ m, ∃ a e, a+e < b ∧ (boSub A a ∩ small m e).Nonempty := by
  constructor
  · rintro ⟨a,ha,hs⟩
    obtain ⟨b,hb,hbt⟩ := exists_between ha
    refine ⟨b,hbt,fun m => ?_⟩
    let e := (b-a)/2
    obtain ⟨hop,hsp⟩ := ho m e (by dsimp [e]; linarith)
    exact ⟨a,e,by dsimp [e]; linarith,(bo_close_open hop).mp ⟨s,hs,hsp⟩⟩
  · rintro ⟨b,hb,hw⟩
    refine ⟨b,hb,mem_closure_iff.mpr ?_⟩
    intro U hu hs
    obtain ⟨m,hf'⟩ := hf U hu hs b
    obtain ⟨a,e,h,⟨y,⟨x,c,hx,hc⟩,hy⟩⟩ := hw m
    have hx' := na y x c hx
    have hy' := nn m e y hy
    obtain ⟨z,hz,hz'⟩ := hf' y (hm m e b (by linarith) hy)
    exact ⟨z,hz,hz' b ⟨x,c,hx,by linarith⟩⟩

end ObsGeom
