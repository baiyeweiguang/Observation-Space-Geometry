import OSGFull.ScalarEquation
import ObsGeom.Local
open LinearMap Module Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def Defines (h : X → Y) (a : X) (c : Y → Z) :=
  let J := (fderiv ℝ h a).toLinearMap
  let N := (fderiv ℝ c (h a)).toLinearMap
  (∃ S ∈ 𝓝 a, ∀ᶠ y in 𝓝 (h a), c y = 0 ↔ y ∈ h '' S) ∧
  range J = ker N ∧ Function.Injective N.dualMap ∧
  range N.dualMap = (range J).dualAnnihilator

theorem chart_completion (h : X → Y) (a : X) (c : Y → Z)
    (hh : ContDiffAt ℝ 1 h a) (hc : ContDiffAt ℝ 1 c (h a))
    (hi : Function.Injective (fderiv ℝ h a))
    (hs : Function.Surjective (fderiv ℝ c (h a)))
    (hz : ∀ᶠ x in 𝓝 a, c (h x) = 0)
    (hd : finrank ℝ X + finrank ℝ Z = finrank ℝ Y) :
    Defines h a c := by
  let J := (fderiv ℝ h a).toLinearMap
  let N := (fderiv ℝ c (h a)).toLinearMap
  have hdj := hh.hasStrictFDerivAt le_rfl
  have hdn := hc.hasStrictFDerivAt le_rfl
  have hz' := (hdn.comp a hdj).hasFDerivAt.unique
    ((hasFDerivAt_const (0:Z) a (𝕜 := ℝ)).congr_of_eventuallyEq hz)
  have he : range J = ker N := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hz' x
    · have ht := N.finrank_range_add_finrank_ker
      rw [show range N = ⊤ from range_eq_top.mpr hs,finrank_top] at ht
      rw [finrank_range_of_inj (f := J) hi]
      omega
  refine ⟨?_,he,dualMap_injective_iff.mpr hs,
    (range_dualMap_eq_dualAnnihilator_ker N).trans (congrArg _ he.symm)⟩
  obtain ⟨p,hp⟩ := J.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  have hp' (v : X) : p (J v) = v := DFunLike.congr_fun hp v
  let L := p.prod N
  have hk : Function.Injective L := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro y hy
    have h0 : p y = 0 := congrArg Prod.fst hy
    have h1 : y ∈ ker N := congrArg Prod.snd hy
    rw [← he] at h1
    obtain ⟨x,rfl⟩ := h1
    rw [hp'] at h0
    rw [h0,map_zero]
  have hu : Function.Bijective L :=
    ⟨hk,(injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_prod,hd])).mp hk⟩
  let F := (LinearEquiv.ofBijective L hu).toContinuousLinearEquiv
  let P := p.toContinuousLinearMap
  refine ObsGeom.local_image h P c a (ContinuousLinearEquiv.refl ℝ X) F ?_
    (P.hasStrictFDerivAt.prodMk hdn) hh.continuousAt P.continuous.continuousAt hz
  have hPJ : P.comp (fderiv ℝ h a) =
      (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap := ContinuousLinearMap.ext hp'
  rw [← hPJ]
  exact P.hasStrictFDerivAt.comp a hdj
end OSG.LocalFamily
