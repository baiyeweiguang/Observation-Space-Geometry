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

noncomputable section
namespace CutRank
variable {X Y Z I : Type*}

/-- An attained finite min-plus decomposition. -/
structure Split (f : X → Y → ℝ) (Z : Type*) where
  left : Z → X → ℝ
  right : Z → Y → ℝ
  upper : ∀ z x y, f x y ≤ left z x + right z y
  hit : ∀ x y, ∃ z, f x y = left z x + right z y

theorem swap {f : X → Y → ℝ} (s : Split f Z) {z x y u v}
    (a : f x y = s.left z x+s.right z y) (b : f u v = s.left z u+s.right z v) :
    f x v + f u y ≤ f x y + f u v := by
  linarith [s.upper z x v,s.upper z u y]

theorem gap_robust {f g : X → Y → ℝ} {e : ℝ} (h : ∀ x y, |g x y-f x y|≤e)
    (x u : X) (y v : Y) (hg : f x y+f u v+4*e < f x v+f u y) :
    g x y+g u v < g x v+g u y := by
  linarith [abs_le.mp (h x y),abs_le.mp (h u v),abs_le.mp (h x v),abs_le.mp (h u y)]

theorem swap_rank [Fintype I] [Fintype Z] {f g : X → Y → ℝ} {e : ℝ}
    (s : Split g Z) (h : ∀ x y, |g x y-f x y|≤e) (x : I → X) (y : I → Y)
    (gap : ∀ i j, i ≠ j → f (x i) (y i)+f (x j) (y j)+4*e <
      f (x i) (y j)+f (x j) (y i)) : Fintype.card I ≤ Fintype.card Z := by
  choose u hu using fun i => s.hit (x i) (y i)
  apply Fintype.card_le_of_injective u
  intro i j hij
  by_contra hd
  have e1 := hu i
  rw [hij] at e1
  exact (gap_robust h _ _ _ _ (gap i j hd)).not_ge (swap s e1 (hu j))

theorem one_sided_swap {f g : X → Y → ℝ} {e : ℝ}
    (h : ∀ x y, f x y≤g x y ∧ g x y≤f x y+e) (x u : X) (y v : Y)
    (hg : f x y+f u v+2*e < f x v+f u y) :
    g x y+g u v < g x v+g u y := by
  linarith [(h x y).2,(h u v).2,(h x v).1,(h u y).1]

theorem row_shift {f : X → Y → ℝ} (s : Split f Z) (a : X → ℝ) (b : Y → ℝ) :
    Nonempty (Split (fun x y => f x y+a x+b y) Z) := by
  refine ⟨⟨fun z x => s.left z x + a x,fun z y => s.right z y + b y,?_,?_⟩⟩
  · intro z x y
    linarith [s.upper z x y]
  · intro x y
    obtain ⟨z,hz⟩ := s.hit x y
    exact ⟨z,by linarith⟩

theorem restrict_vars {U V : Type*} {f : X → Y → ℝ} (s : Split f Z)
    (u : U → X) (v : V → Y) : Nonempty (Split (fun i j => f (u i) (v j)) Z) :=
  ⟨⟨fun z i => s.left z (u i),fun z j => s.right z (v j),
    fun z i j => s.upper z (u i) (v j),fun i j => s.hit (u i) (v j)⟩⟩

theorem bounded {f : X → ℝ} (a : ℝ) (h : ∀ x, a ≤ f x) :
    BddBelow (Set.range f) := by
  refine ⟨a,?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

end CutRank
