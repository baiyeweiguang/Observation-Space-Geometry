import OSGFull.NormalInverse
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


def Stationary (K : X × Y → ℝ) (a : X × Y)
    (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r) : Prop :=
  z a = 0 ∧ Smooth U (a.1,0) ∧ Smooth V (0,a.2) ∧ Smooth z a ∧
  (∀ᶠ b in 𝓝 a, K b = U (b.1,z b) + V (z b,b.2) ∧
    ∀ h, fderiv ℝ U (b.1,z b) (0,h) + fderiv ℝ V (z b,b.2) (h,0) = 0) ∧
  (∀ h k, fderiv ℝ (fderiv ℝ U) (a.1,0) (0,h) (0,k) +
    fderiv ℝ (fderiv ℝ V) (0,a.2) (h,0) (k,0) = ∑ i, h i * k i)

end OSG.Normal
