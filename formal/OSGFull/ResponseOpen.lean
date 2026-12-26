import OSGFull.ResponseSamples
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OSG.Responses
abbrev Space (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def positive (δ : ℝ) : Set (Space n) := {x | ∀ i, x i ∈ Ioo 0 δ}

def patch (g : Space n → Space n) (V : Set (Space n)) :=
  ∃ U : Set (Space n), IsOpen U ∧ U.Nonempty ∧ ∃ h : Space n → Space n,
    ContinuousOn h U ∧ MapsTo h U V ∧ ∀ y ∈ U, g (h y) = y

theorem open_patch (g : Space n → Space n)
    (hg : ContDiffAt ℝ 1 g 0) (hd : Function.Injective (fderiv ℝ g 0))
    (δ : ℝ) (hδ : 0 < δ) : patch g (positive δ) := by
  let L := (fderiv ℝ g 0).toLinearMap
  let e := (LinearEquiv.ofBijective L
    ⟨hd,LinearMap.injective_iff_surjective.mp hd⟩).toContinuousLinearEquiv
  have h : HasStrictFDerivAt g (e : Space n →L[ℝ] Space n) 0 :=
    hg.hasStrictFDerivAt le_rfl
  let f := h.toOpenPartialHomeomorph g
  have h0 : 0 ∈ f.source := h.mem_toOpenPartialHomeomorph_source
  have hop : IsOpen (positive δ : Set (Space n)) := by
    rw [positive,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp f.open_source 0 h0
  let x : Space n := fun _ => min δ r / 2
  have hxr : x ∈ f.source := by
    apply hs
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (by unfold x;positivity)]
    unfold x
    linarith [min_le_right δ r]
  have hxδ : x ∈ positive δ := by
    intro i
    exact ⟨by unfold x; positivity,by unfold x;linarith [min_le_left δ r]⟩
  let W := f.source ∩ positive δ
  refine ⟨f '' W,f.isOpen_image_of_subset_source (f.open_source.inter hop) inter_subset_left,
    ⟨_,x,⟨hxr,hxδ⟩,rfl⟩,f.symm,f.continuousOn_symm.mono ?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact f.map_source hz.1
  · rintro _ ⟨z,hz,rfl⟩
    rw [f.left_inv hz.1]
    exact hz.2
  · rintro _ ⟨z,hz,rfl⟩
    rw [f.left_inv hz.1]
    rfl

end OSG.Responses
