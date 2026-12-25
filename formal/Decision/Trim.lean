import Decision.Choice
namespace Decision
noncomputable section
variable {X Y : Type*}

def best (v : X → ℝ) (x : X) := ∀ z, v x≤v z
def masked (v : X → ℝ) (P : X → Prop) (x : X) :=
  P x ∧ ∀ z, P z → v x≤v z

theorem restrict_best (v : X → ℝ) (P : X → Prop) (hx : ∃ x,best v x)
    (hs : ∀ x,best v x → P x) (x : X) : masked v P x ↔ best v x := by
  constructor
  · intro h y
    obtain ⟨z,hz⟩ := hx
    exact (h.2 z (hs z hz)).trans (hz y)
  · intro h
    exact ⟨hs x h,fun z _ => h z⟩

theorem merge_mask (f g h : X → ℝ) (P Q : X → Prop)
    (he : ∃ x, best (fun i => f i+g i+h i) x)
    (a : ∀ x, best (fun i => f i+(g i+h i)) x → P x)
    (b : ∀ x, best (fun i => g i+(f i+h i)) x → Q x) (x : X) :
    masked (fun i => f i+g i+h i) (fun i => P i ∧ Q i) x ↔
      best (fun i => f i+g i+h i) x := by
  apply restrict_best _ _ he
  intro z hz
  constructor
  · apply a
    intro w
    linarith [hz w]
  · apply b
    intro w
    linarith [hz w]

theorem hide_best (f : X × Y → ℝ) (g h : X → ℝ)
    (low : ∀ x y,g x≤f (x,y)) (hit : ∀ x,∃ y,g x=f (x,y)) (x : X) :
    best (fun u => g u+h u) x ↔ ∃ y, best (fun z => f z+h z.1) (x,y) := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := hit x
    refine ⟨y,?_⟩
    rintro ⟨u,v⟩
    change f (x,y)+h x≤f (u,v)+h u
    linarith [hx u,low u v]
  · rintro ⟨y,hy⟩ u
    obtain ⟨v,hv⟩ := hit u
    have t : f (x,y)+h x≤f (u,v)+h u := hy (u,v)
    linarith [low x y]

theorem budget_mask (f h : X → ℝ) (b : ℝ)
    (osc : ∀ x y,h x-h y≤b) (x y : X) (hx : best (fun i => f i+h i) x) :
    f x≤f y+b := by linarith [hx y,osc y x]

theorem incoming_budget {a b c d e M : ℝ} (h : a+c≤b+d+e) (hM : d-c≤M) :
    a≤b+M+e := by linarith

theorem joint_mask (f g : X → ℝ) (a b e B : ℝ) (y : X)
    (hf : a=f y) (hg : g y≤b+B) (x : X) (hx : f x+g x≤f y+g y+e)
    (hb : b≤g x) : f x≤a+B+e := by linarith

theorem intersection (f g : X → ℝ) (a b : ℝ) (ha : ∀ u,a≤f u) (hb : ∀ u,b≤g u)
    (z : X) (hz : f z=a ∧ g z=b) (x : X) :
    best (fun i => f i+g i) x ↔ f x=a ∧ g x=b := by
  constructor
  · intro h
    constructor <;> linarith [h z,ha x,hb x]
  · intro he y
    linarith [ha y,hb y]

theorem hide_zero (f : X × Y → ℝ) (g : X → ℝ) (h : ∀ x,0≤g x)
    (lo : ∀ x y,g x≤f (x,y)) (hi : ∀ x,∃ y,g x=f (x,y)) (x : X) :
    g x=0 ↔ ∃ y,f (x,y)=0 := by
  constructor
  · intro hg
    obtain ⟨y,hy⟩ := hi x
    exact ⟨y,hy.symm.trans hg⟩
  · rintro ⟨y,hy⟩
    exact le_antisymm ((lo x y).trans hy.le) (h x)

end
end Decision
