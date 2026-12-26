import OSGFull.NormalInverse
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def partialY (K : X × Y → ℝ) (b : X × Y) :=
  (fderiv ℝ K b).comp (ContinuousLinearMap.inr ℝ X Y)

theorem partial_smooth (hk : Smooth K a) : Smooth (partialY K) a :=
  hk.grad.mono fun _ h =>
    ((ContinuousLinearMap.inr ℝ X Y).precomp ℝ :
      ((X × Y →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] ℝ))).contDiff.contDiffAt.comp _ h

theorem partial_eq (hk : ContDiffAt ℝ ∞ K a) :
    partialY K a = fderiv ℝ (fun y => K (a.1,y)) a.2 := by
  have h := (hasFDerivAt_const a.1 a.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id a.2)
  exact ((hk.differentiableAt (by simp)).hasFDerivAt.comp a.2 h).fderiv.symm

theorem partial_deriv (hk : Smooth K a) (v : Y) :
    fderiv ℝ (partialY K) a (0,v) =
      fderiv ℝ (fderiv ℝ (fun y => K (a.1,y))) a.2 v := by
  have h := (hasFDerivAt_const a.1 a.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id a.2)
  have he : fderiv ℝ (fun y => K (a.1,y)) =ᶠ[𝓝 a.2] partialY K ∘ Prod.mk a.1 := by
    filter_upwards [h.continuousAt.eventually hk] with y hy
    exact (partial_eq (a := (a.1,y)) hy).symm
  have hd := ((partial_smooth hk).atPoint.differentiableAt (by simp)).hasFDerivAt.comp a.2 h
  exact (DFunLike.congr_fun (hd.congr_of_eventuallyEq he).fderiv v).symm

def pairDual (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] :
    (Y →L[ℝ] ℝ) ≃L[ℝ] Y :=
  ((Module.finBasis ℝ Y).toDualEquiv.trans
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ Y ≃ₗ[ℝ] (Y →L[ℝ] ℝ))).toContinuousLinearEquiv.symm

variable [FiniteDimensional ℝ Y]

def implicitMap (K : X × Y → ℝ) (b : X × Y) := (b.1,pairDual Y (partialY K b))

theorem implicit_smooth (hk : Smooth K a) : Smooth (implicitMap K) a :=
  (partial_smooth hk).mono fun _ h =>
    contDiffAt_fst.prodMk ((pairDual Y).contDiff.contDiffAt.comp _ h)

theorem implicit_regular (hk : Smooth K a)
    (hp : ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => K (a.1,y))) a.2 v v) :
    Function.Injective (fderiv ℝ (implicitMap K) a) := by
  have hd := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk
    ((pairDual Y).toContinuousLinearMap.hasFDerivAt.comp a
      ((partial_smooth hk).atPoint.differentiableAt (by simp)).hasFDerivAt)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ he
  have h : (u,pairDual Y (fderiv ℝ (partialY K) a (u,v))) = 0 :=
    (DFunLike.congr_fun hd.fderiv (u,v)).symm.trans he
  have hu : u = 0 := congrArg Prod.fst h
  subst u
  have hv : pairDual Y (fderiv ℝ (partialY K) a (0,v)) = 0 := congrArg Prod.snd h
  rw [map_eq_zero_iff _ (pairDual Y).injective,partial_deriv hk] at hv
  by_cases hv' : v = 0
  · exact Prod.ext rfl hv'
  exact absurd (DFunLike.congr_fun hv v) (hp v hv').ne'

end OSG.Normal
