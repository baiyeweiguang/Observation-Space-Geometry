import OSGFull.NormalLeftNear
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem vertical {V : Coord r × Y → ℝ} {z w : X × Y → Coord r} (p : Fin r → X)
    (hv : Smooth V (0,a.2)) (hz : Smooth z a) (h0 : z a = 0)
    (hw : Smooth w a) (hd : ∀ t, fderiv ℝ z a (combination p t,0) = -t)
    (hdw : ∀ u, fderiv ℝ w a (u,0) = 0)
    (he : ∀ᶠ b in 𝓝 a, ∀ k, fderiv ℝ V (z b,b.2) (k,0) = -Leg.pair k (w b))
    (h k : Coord r) : fderiv ℝ (fderiv ℝ V) (0,a.2) (h,0) (k,0) = 0 := by
  have hz' := (hz.atPoint.differentiableAt (by simp)).hasFDerivAt.prodMk
    (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt
  have hd' : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (0,a.2)) (z a,a.2) := by
    rw [h0]
    exact (hv.grad.atPoint.differentiableAt (by simp)).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ ℝ (k,(0:Y))).hasFDerivAt.comp a (hd'.comp a hz')
  have h2 := ((Leg.pair k).hasFDerivAt.comp a
    (hw.atPoint.differentiableAt (by simp)).hasFDerivAt).neg
  have eq := DFunLike.congr_fun
    (h1.unique (h2.congr_of_eventuallyEq (he.mono fun _ h' => h' k))) (combination p (-h),0)
  change fderiv ℝ (fderiv ℝ V) (0,a.2) (fderiv ℝ z a (combination p (-h),0),0) (k,0) =
    -Leg.pair k (fderiv ℝ w a (combination p (-h),0)) at eq
  rw [hd,neg_neg,hdw,map_zero,neg_zero] at eq
  exact eq

end OSG.Normal
