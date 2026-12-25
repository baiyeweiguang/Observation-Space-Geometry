import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChainCert
noncomputable section
variable {A B Y : Type*}

def encloses (F : A → Y → ℝ) (L U : Y → ℝ) (p : Y → A) : Prop :=
  (∀ a y,L y ≤ F a y) ∧ (∀ y,F (p y) y ≤ U y)

theorem join {F : A → Y → ℝ} {G : B → Y → ℝ} {l u r v : Y → ℝ}
    {p : Y → A} {q : Y → B} (hf : encloses F l u p) (hg : encloses G r v q) :
    encloses (fun z : A × B => fun y => F z.1 y + G z.2 y)
      (fun y => l y+r y) (fun y => u y+v y) (fun y => (p y,q y)) :=
  ⟨fun z y => add_le_add (hf.1 z.1 y) (hg.1 z.2 y),
    fun y => add_le_add (hf.2 y) (hg.2 y)⟩

theorem roll {F : A → B → ℝ} {l u : B → ℝ} {p : B → A}
    {G : B → Y → ℝ} {L U : Y → ℝ} {q : Y → B} (hf : encloses F l u p)
    (hl : ∀ b y,L y ≤ l b+G b y) (hu : ∀ y,u (q y)+G (q y) y ≤ U y) :
    encloses (fun z : A × B => fun y => F z.1 z.2+G z.2 y)
      L U (fun y => (p (q y),q y)) := by
  constructor
  · exact fun z y => le_trans (hl z.2 y) (add_le_add_left (hf.1 z.1 z.2) _)
  · exact fun y => le_trans (add_le_add_left (hf.2 (q y)) _) (hu y)

theorem regret {F : A → Y → ℝ} {l u : Y → ℝ} {p : Y → A}
    (h : encloses F l u p) (g : Y → ℝ) {y : Y} {e : ℝ}
    (ht : ∀ z,u y+g y ≤ l z+g z+e) (a : A) (z : Y) :
    F (p y) y+g y ≤ F a z+g z+e := by
  linarith [h.1 a z,h.2 y,ht z]

theorem dominated {F : A → Y → ℝ} {G : B → Y → ℝ} {l u r v : Y → ℝ}
    {p : Y → A} {q : Y → B} (hf : encloses F l u p) (hg : encloses G r v q)
    (h : ∀ y,u y ≤ r y) (b : B) (y : Y) :
    F (p y) y ≤ G b y := le_trans (hf.2 y) (le_trans (h y) (hg.1 b y))

theorem merge_pad {l u r v g : ℝ} (hl : l≤g) (hu : g≤u)
    (hl' : r≤l) (hu' : u≤v) : r≤g ∧ g≤v := ⟨hl'.trans hl,hu.trans hu'⟩

theorem competing {a b f g : ℝ} (ha : a≤f) (hb : b≤g) :
    min a b ≤ min f g := min_le_min ha hb

end
end ChainCert
