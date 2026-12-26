import OSGFull.CostManyRun
open Matrix ObsGeom OSG.Many Finset Module
noncomputable section
namespace OSG.CostMany
variable {I : Type}

theorem gram_iff {R : Type} [Fintype R] [DecidableEq R] (A : Table R) :
    D A ≠ 0 ↔ LinearIndependent ℝ A.row := by
  have he : LinearIndependent ℝ A.row ↔ A.rank = Fintype.card R := by
    rw [linearIndependent_iff_card_eq_finrank_span,rank_eq_finrank_span_row,eq_comm]
    rfl
  rw [he]
  constructor
  · intro h
    rw [← rank_self_mul_transpose A]
    exact rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  · exact fun h => (gram_pos A h).ne'

def nextIndex (s : Finset I) (i : I) (j : Option s) : I :=
  match j with
  | none => i
  | some k => k.val

variable [DecidableEq I]
def trial (s : Finset I) (i : I) (a : Data I) :=
  D (selected (axes a) (nextIndex s i))

theorem trial_expr (s : Finset I) (i : I) (hs : s.card ≤ 3) :
    Expr (inputs I) (trial s i) 720 := by
  have hc : Fintype.card (Option s) ≤ 4 := by
    rw [Fintype.card_option,Fintype.card_coe]; omega
  let A := fun a : Data I => selected (axes a) (nextIndex s i)
  exact det_expr (fun a => G (A a)) hc (gram_expr A
    (fun j k => rot_read (Set.Subset.refl _) (nextIndex s i j) k 2))

theorem trial_iff (s : Finset I) (i : I) (a : Data I)
    (h : LinearIndepOn ℝ (axes a).row ↑s) :
    trial s i a = 0 ↔ (axes a).row i ∈ Submodule.span ℝ ((axes a).row '' ↑s) := by
  apply not_iff_not.mp
  change D (selected (axes a) (nextIndex s i)) ≠ 0 ↔ _
  rw [gram_iff,linearIndependent_option]
  have he : Set.range ((selected (axes a) (nextIndex s i)).row ∘ some) =
      (axes a).row '' ↑s := (Set.image_eq_range (axes a).row (↑s : Set I)).symm
  rw [he]
  exact and_iff_right h

end OSG.CostMany
