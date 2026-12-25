import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Ring

namespace Decision
noncomputable section
variable {X : Type*}

structure Game (X : Type*) where
  cost : X → ℝ
  val : (X → ℝ) → ℝ

def win (f : Game X) (h : X → ℝ) (x : X) := f.cost x+h x=f.val h
def loss (f : Game X) (h : X → ℝ) (x : X) := f.cost x+h x-f.val h
def normal (f : Game X) (x : X) := f.cost x-f.val 0
def reply (f : Game X) (h : X → ℝ) := f.val h-f.val 0
def live (f : Game X) (C : (X → ℝ) → Prop) (x : X) := ∃ h, C h ∧ win f h x
def same (f g : Game X) (C : (X → ℝ) → Prop) :=
  ∀ h,C h → ∀ x, (win f h x ↔ win g h x)
def realized (f : Game X) (C : (X → ℝ) → Prop) :=
  ∀ h,C h → (∀ x,f.val h≤f.cost x+h x) ∧ ∃ x,win f h x

variable {f g k : Game X} {C : (X → ℝ) → Prop}
theorem same_refl (f : Game X) (C : (X → ℝ) → Prop) : same f f C :=
  fun _ _ _ => Iff.rfl

theorem same_symm (h : same f g C) : same g f C := fun p hp x => (h p hp x).symm

theorem same_trans (h : same f g C) (i : same g k C) : same f k C :=
  fun p hp x => (h p hp x).trans (i p hp x)

theorem loss_pos (hf : realized f C) (h : X → ℝ) (hh : C h) (x : X) : 0≤loss f h x :=
  sub_nonneg.mpr ((hf h hh).1 x)

theorem win_iff (f : Game X) (h : X → ℝ) (x : X) : win f h x ↔ loss f h x=0 :=
  sub_eq_zero.symm

theorem response_identity (f : Game X) (h : X → ℝ) (x : X) :
    loss f h x=normal f x+h x-reply f h := by
  unfold loss normal reply
  ring

theorem same_live (hs : same f g C) (x : X) : live f C x ↔ live g C x := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,(hs p hp x).mp h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,(hs p hp x).mpr h⟩

theorem normal_on_live (hs : same f g C) (hr : ∀ h, C h → reply f h=reply g h)
    (x : X) (hx : live f C x) : normal f x = normal g x := by
  obtain ⟨p,hp,h⟩ := hx
  have a := (win_iff f p x).mp h
  have b := (win_iff g p x).mp ((hs p hp x).mp h)
  linarith [response_identity f p x,response_identity g p x,hr p hp]

theorem stat_sufficient (hf : realized f C) (hg : realized g C)
    (hl : ∀ x, live f C x ↔ live g C x)
    (he : ∀ x, live f C x → normal f x=normal g x) : same f g C := by
  intro h hh x
  obtain ⟨y,hy⟩ := (hf h hh).2
  obtain ⟨z,hz⟩ := (hg h hh).2
  have a := he y ⟨h,hh,hy⟩
  have b := he z ((hl z).mpr ⟨h,hh,hz⟩)
  have eq : reply f h=reply g h := by
    have ha := (win_iff f h y).mp hy
    have hb := (win_iff g h z).mp hz
    linarith [loss_pos hf h hh z,loss_pos hg h hh y,response_identity f h y,
      response_identity g h y,response_identity f h z,response_identity g h z]
  constructor
  · intro hx
    rw [win_iff,response_identity,← eq,← he x ⟨h,hh,hx⟩,← response_identity]
    exact (win_iff _ _ _).mp hx
  · intro hx
    rw [win_iff,response_identity,eq,he x ((hl x).mpr ⟨h,hh,hx⟩),← response_identity]
    exact (win_iff _ _ _).mp hx

end
end Decision
