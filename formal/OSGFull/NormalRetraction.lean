import OSGFull.NormalInverse
open Filter Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def step (L : Y →L[ℝ] X) : X × Y →L[ℝ] X :=
  ContinuousLinearMap.fst ℝ X Y + L.comp (ContinuousLinearMap.snd ℝ X Y)
def adjust (F : X → Y) (L : Y →L[ℝ] X) (w : X × Y) := (w.1,F (step L w))

theorem step_zero (L : Y →L[ℝ] X) (x : X) : step L (x,0) = x := by
  change x + L 0 = x
  simp

theorem regular_adjust {F : X → Y} {a : X} (hf : Smooth F a) (L : Y →L[ℝ] X)
    (hi : Function.Injective ((fderiv ℝ F a).comp L)) :
    Smooth (adjust F L) (a,0) ∧ Function.Injective (fderiv ℝ (adjust F L) (a,0)) := by
  have ht : Tendsto (step L) (𝓝 (a,0)) (𝓝 a) := by
    simpa only [step_zero] using (step L).continuous.tendsto (a,0)
  constructor
  · filter_upwards [ht.eventually hf] with w hw
    exact contDiffAt_fst.prodMk (hw.comp _ (step L).contDiff.contDiffAt)
  have hD : HasFDerivAt F (fderiv ℝ F a) (step L (a,0)) := by
    rw [step_zero]
    exact (hf.atPoint.differentiableAt (by simp)).hasFDerivAt
  have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk
    (hD.comp (a,0) (step L).hasFDerivAt)
  change Function.Injective (fderiv ℝ (fun x => ((ContinuousLinearMap.fst ℝ X Y) x,
      (F ∘ step L) x)) (a,0))
  rw [h.fderiv]
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  have hx : x = x' := congrArg Prod.fst he
  subst x'
  have hh : fderiv ℝ F a (x + L y) = fderiv ℝ F a (x + L y') := congrArg Prod.snd he
  rw [map_add,map_add] at hh
  exact Prod.ext rfl (hi (add_left_cancel hh))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem retraction {F : X → Y} {a : X} (hf : Smooth F a) (L : Y →L[ℝ] X)
    (hi : Function.Injective ((fderiv ℝ F a).comp L)) :
    ∃ q : X × Y → Y, q (a,F a) = 0 ∧ Smooth q (a,F a) ∧
      (∀ᶠ x in 𝓝 a, q (x,F x) = 0) ∧
      ∀ᶠ w : X × Y in 𝓝 (a,F a), F (w.1 + L (q w)) = w.2 := by
  obtain ⟨h,h'⟩ := regular_adjust hf L hi
  obtain ⟨g,he,hg,hl,hr⟩ := inverse h h'
  have hz (x : X) : adjust F L (x,0) = (x,F x) := by simp [adjust,step_zero]
  rw [hz] at he hg hr
  refine ⟨Prod.snd ∘ g,congrArg Prod.snd he,?_,?_,?_⟩
  · exact hg.mono fun _ hw => contDiffAt_snd.comp _ hw
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hl] with x hx
    change g (adjust F L (x,0)) = (x,0) at hx
    rw [hz] at hx
    exact congrArg Prod.snd hx
  · filter_upwards [hr] with w hw
    have hh := congrArg Prod.fst hw
    change (g w).1 = w.1 at hh
    have hh' : F ((g w).1 + L (g w).2) = w.2 := congrArg Prod.snd hw
    rw [hh] at hh'
    exact hh'
end OSG.Normal
