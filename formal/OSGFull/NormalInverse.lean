import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OSGFull.MixedBoundBase
import OSGFull.LocalAnalytic
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Smooth (f : X → Y) (a : X) := ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x

theorem Smooth.atPoint {f : X → Y} {a : X} (h : Smooth f a) : ContDiffAt ℝ ∞ f a :=
  h.self_of_nhds

theorem Smooth.comp {g : Y → Z} {f : X → Y} {a : X}
    (hg : Smooth g (f a)) (hf : Smooth f a) : Smooth (g ∘ f) a := by
  filter_upwards [hf,hf.atPoint.continuousAt.eventually hg] with x hx hy
  exact hy.comp x hx

theorem Smooth.grad {f : X → Y} {a : X} (h : Smooth f a) : Smooth (fderiv ℝ f) a :=
  h.mono fun _ hx => hx.fderiv_right (by simp)

variable [FiniteDimensional ℝ X]
theorem bijective {f : X → X} {a : X} (hf : ContDiffAt ℝ ∞ f a)
    (h : Function.Injective (fderiv ℝ f a)) :
    ∃ L : X ≃L[ℝ] X, HasFDerivAt f (L : X →L[ℝ] X) a := by
  let D := (fderiv ℝ f a).toLinearMap
  let e := (LinearEquiv.ofBijective D
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv
  exact ⟨e,(hf.differentiableAt (by simp)).hasFDerivAt⟩

theorem inverse {f : X → X} {a : X} (hf : Smooth f a)
    (hi : Function.Injective (fderiv ℝ f a)) :
    ∃ g : X → X, g (f a) = a ∧ Smooth g (f a) ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  obtain ⟨L,hL⟩ := bijective hf.atPoint hi
  let e := hf.atPoint.toOpenPartialHomeomorph f hL (by simp)
  have ha : a ∈ e.source := hf.atPoint.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hb : f a ∈ e.target := e.map_source ha
  have he : e.symm (f a) = a := e.left_inv ha
  have hleft : ∀ᶠ x in 𝓝 a, e.symm (f x) = x :=
    (e.open_source.eventually_mem ha).mono fun _ hx => e.left_inv hx
  have hright : ∀ᶠ y in 𝓝 (f a), f (e.symm y) = y :=
    (e.open_target.eventually_mem hb).mono fun _ hy => e.right_inv hy
  refine ⟨e.symm,he,?_,hleft,hright⟩
  have hs : ContDiffAt ℝ ∞ e.symm (f a) := hf.atPoint.to_localInverse hL (by simp)
  have ht := hs.continuousAt.tendsto
  rw [he] at ht
  have h1 := (hs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [h1,hright.eventually_nhds,ht.eventually hf,e.open_target.eventually_mem hb]
    with y hy hyy hz htar
  have dh := (hz.differentiableAt (by simp)).hasFDerivAt.comp y
    (hy.differentiableAt le_rfl).hasFDerivAt
  have hh := dh.unique ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hyy)
  have surj : Function.Surjective (fderiv ℝ f (e.symm y)) :=
    fun u => ⟨fderiv ℝ (⇑e.symm) y u,DFunLike.congr_fun hh u⟩
  obtain ⟨L',hL'⟩ := bijective hz
    ((LinearMap.injective_iff_surjective (f := (fderiv ℝ f (e.symm y)).toLinearMap)).mpr surj)
  exact e.contDiffAt_symm htar hL' hz

end OSG.Normal
