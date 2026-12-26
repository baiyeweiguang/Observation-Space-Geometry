import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Filter
open scoped Topology
namespace OSG.Branch
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The graph of the zero set of g near a regular point. Its tangent is in
the kernel of the full (time, state) derivative. -/
theorem graph (g : ℝ × X → X) (D : ℝ × X →L[ℝ] X) (a : ℝ × X)
    (hg : g a = 0) (hd : HasFDerivAt g D a) (hc : ContDiffAt ℝ 3 g a)
    (hi : Function.Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ X))) :
    ∃ x : ℝ → X, x a.1 = a.2 ∧ ContDiffAt ℝ 3 x a.1 ∧
      (∀ᶠ t in 𝓝 a.1, g (t,x t) = 0) ∧
      (∀ᶠ p in 𝓝 a, g p = 0 → x p.1 = p.2) ∧ D (1, deriv x a.1) = 0 := by
  have h : IsContDiffImplicitAt 3 g D a := ⟨hd,hc,hi,by norm_num⟩
  have hu : ∀ᶠ p in 𝓝 a, g p = 0 → h.implicitFunction p.1 = p.2 := by
    have e : ∀ᶠ p in 𝓝 a, h.implicitFunctionData.implicitFunction p.1 (g p) = p :=
      h.implicitFunctionData.implicitFunction_apply_image
    filter_upwards [e] with p hp he
    rw [h.implicitFunction_def]
    change (h.implicitFunctionData.implicitFunction p.1 (g a)).2 = p.2
    rw [hg, ← he, hp]
  have ha := hu.self_of_nhds hg
  have hs := h.apply_implicitFunction
  rw [hg] at hs
  refine ⟨h.implicitFunction, ha, h.contDiffAt_implicitFunction, hs, hu, ?_⟩
  have hx := (h.contDiffAt_implicitFunction.differentiableAt h.one_le).hasDerivAt
  have ht : HasDerivAt (fun t => (t,h.implicitFunction t)) (1,deriv h.implicitFunction a.1) a.1 := by
    simpa using ((hasDerivAt_id' a.1).hasFDerivAt.prodMk hx.hasFDerivAt).hasDerivAt
  have he := hd.comp_hasDerivAt_of_eq a.1 ht (by simp [ha])
  exact he.unique ((hasDerivAt_const a.1 (0:X)).congr_of_eventuallyEq hs)
end OSG.Branch

