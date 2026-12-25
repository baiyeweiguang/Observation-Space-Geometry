import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Cost relations keep the difference between attained and open endpoints. -/
noncomputable section
namespace ObsGeom
variable {S X Y : Type*}

/-- A cost relation can have an empty fibre at a given boundary. -/
def bcCut (A : S → X → ℝ → Prop) (s : S) (t : ℝ) : Prop :=
  ∃ x a, A s x a ∧ a ≤ t

def bcProd (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop)
    (s : S) (w : X × Y) (d : ℝ) : Prop :=
  ∃ a b, A s w.1 a ∧ B s w.2 b ∧ a+b = d

def bcJoin (P Q : S → ℝ → Prop) (s : S) (t : ℝ) : Prop :=
  ∃ a b, P s a ∧ Q s b ∧ a+b ≤ t

theorem bc_cut_join (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop) :
    bcCut (bcProd A B) = bcJoin (bcCut A) (bcCut B) := by
  funext s t
  apply propext
  constructor
  · rintro ⟨w,d,⟨a,b,ha,hb,rfl⟩,hd⟩
    exact ⟨a,b,⟨w.1,a,ha,le_rfl⟩,⟨w.2,b,hb,le_rfl⟩,hd⟩
  · rintro ⟨a,b,⟨x,c,hx,hc⟩,⟨y,d,hy,hd⟩,h⟩
    exact ⟨(x,y),c+d,⟨c,d,hx,hy,rfl⟩,(add_le_add hc hd).trans h⟩

theorem bc_join_comm (P Q : S → ℝ → Prop) :
    bcJoin P Q = bcJoin Q P := by
  funext s t
  apply propext
  constructor <;> rintro ⟨a,b,ha,hb,h⟩ <;> exact ⟨b,a,hb,ha,by linarith⟩

theorem bc_join_assoc (P Q R : S → ℝ → Prop) :
    bcJoin (bcJoin P Q) R = bcJoin P (bcJoin Q R) := by
  funext s t
  apply propext
  constructor
  · rintro ⟨c,d,⟨a,b,ha,hb,h⟩,hd,k⟩
    exact ⟨a,b+d,ha,⟨b,d,hb,hd,le_rfl⟩,by linarith⟩
  · rintro ⟨a,c,ha,⟨b,d,hb,hd,h⟩,k⟩
    exact ⟨a+b,d,⟨a,b,ha,hb,le_rfl⟩,hd,by linarith⟩

theorem bc_cut_forget (A : S × Y → X → ℝ → Prop) (s : S) (t : ℝ) :
    bcCut (fun u (p : Y × X) => A (u,p.1) p.2) s t ↔ ∃ y, bcCut A (s,y) t := by
  constructor
  · rintro ⟨w,a,h,k⟩
    exact ⟨w.1,w.2,a,h,k⟩
  · rintro ⟨y,x,a,h,k⟩
    exact ⟨(y,x),a,h,k⟩

def bcBest (A : S → X → ℝ → Prop) (s : S) (x : X) (a : ℝ) : Prop :=
  A s x a ∧ ∀ y b, A s y b → a ≤ b

theorem bc_best_prod (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop)
    (s : S) (w : X × Y) (d : ℝ) :
    bcBest (bcProd A B) s w d ↔
    ∃ a b, bcBest A s w.1 a ∧ bcBest B s w.2 b ∧ a+b = d := by
  constructor
  · rintro ⟨⟨a,b,ha,hb,rfl⟩,h⟩
    refine ⟨a,b,⟨ha,?_⟩,⟨hb,?_⟩,rfl⟩
    · intro y c hy
      exact le_of_add_le_add_right (h (y,w.2) (c+b) ⟨c,b,hy,hb,rfl⟩)
    · intro y c hy
      exact le_of_add_le_add_left (h (w.1,y) (a+c) ⟨a,c,ha,hy,rfl⟩)
  · rintro ⟨a,b,⟨ha,fa⟩,⟨hb,fb⟩,rfl⟩
    refine ⟨⟨a,b,ha,hb,rfl⟩,?_⟩
    rintro v e ⟨c,f,hc,hf,rfl⟩
    exact add_le_add (fa _ _ hc) (fb _ _ hf)

theorem bc_global_prod (A : S → X → ℝ → Prop) (B : S → Y → ℝ → Prop)
    (s : S) (w : X × Y) (d : ℝ) :
    (bcProd A B s w d ∧ ∀ u v e, bcProd A B u v e → d ≤ e) ↔
    (∃ a b, bcBest A s w.1 a ∧ bcBest B s w.2 b ∧ a+b = d) ∧
      ∀ u t, bcJoin (bcCut A) (bcCut B) u t → d ≤ t := by
  rw [← bc_best_prod, ← bc_cut_join]
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨⟨hw,h s⟩,?_⟩
    rintro u t ⟨v,e,hv,he⟩
    exact (h u v e hv).trans he
  · rintro ⟨⟨hw,_⟩,h⟩
    exact ⟨hw,fun u v e hv => h u e ⟨v,e,hv,le_rfl⟩⟩

end ObsGeom
