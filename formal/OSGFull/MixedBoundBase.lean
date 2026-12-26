import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import CutRank.Rank
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def mixed (K : X × Y → ℝ) (a : X × Y) : X →L[ℝ] Y →L[ℝ] ℝ :=
  (((fderiv ℝ (fderiv ℝ K) a).comp (ContinuousLinearMap.inl ℝ X Y)).flip.comp
    (ContinuousLinearMap.inr ℝ X Y)).flip

theorem mixed_apply (K : X × Y → ℝ) (a : X × Y) (u : X) (v : Y) :
    mixed K a u v = fderiv ℝ (fderiv ℝ K) a (u,0) (0,v) := rfl

abbrev Coord (r : ℕ) := Fin r → ℝ

def order (K : X × Y → ℝ) (a : X × Y) : ℕ :=
  finrank ℝ (LinearMap.range (mixed K a).toLinearMap)

end OSG.MixedBound
