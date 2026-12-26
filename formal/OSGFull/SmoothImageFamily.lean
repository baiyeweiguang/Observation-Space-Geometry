import OSGFull.SmoothImageScalar
import OSGFull.LocalSystem
import OSGFull.WheelRegular
open Matrix Module OSG.Four OSG.LocalFamily Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.SmoothImage

theorem submersion_near {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ ω f x) (hs : Function.Surjective (fderiv ℝ f x)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ Function.Surjective (fderiv ℝ f y) := by
  have he : LinearMap.range (fderiv ℝ f x).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  have hL : ∀ᶠ L : X →L[ℝ] Y in 𝓝 (fderiv ℝ f x),
      finrank ℝ Y ≤ finrank ℝ (LinearMap.range L.toLinearMap) := by
    apply (Wheel.rank_open (X := X) (Y := Y) (finrank ℝ Y)).mem_nhds
    change finrank ℝ Y ≤ finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)
    rw [he,finrank_top]
  filter_upwards [hf.eventually (by simp),
    (hf.continuousAt_fderiv (by simp)).eventually hL] with y hy hy'
  refine ⟨hy.of_le (by simp),?_⟩
  change Function.Surjective (fderiv ℝ f y).toLinearMap
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hy'))

variable {A B : Type} [Fintype A] [Fintype B]

def scalar (x : Image A B) (z : Lift A B) (r : Row A B) (c : Pixel → ℝ) : Prop :=
  Eqn x z r c ∧ ContDiffAt ℝ ω c (read r x) ∧
    ∀ᶠ u in 𝓝 (read r x), ContDiffAt ℝ ∞ c u ∧ fderiv ℝ c u ≠ 0

def regularFamily (c : Row A B → Pixel → ℝ) (x : Image A B) : Prop :=
  ContDiffAt ℝ ω (equations c) x ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (equations c) y ∧ Function.Surjective (fderiv ℝ (equations c) y)

theorem analytic_system {x : Image A B} {z : Lift A B} {l : Covectors A B}
    (h : Tests x z l) (hz : ∀ r, compatible (read r x,z r)) :
    ∃ c : Row A B → Pixel → ℝ, (∀ r, scalar x z r (c r)) ∧
      ContDiffAt ℝ ω (equations c) x ∧ Function.Surjective (fderiv ℝ (equations c) x) := by
  have hh (r : Row A B) : ∃ c : Pixel → ℝ, scalar x z r c ∧ ∃ a : ℝ, a ≠ 0 ∧
      ∀ d, l r (jac x z r (d,0)) = a * fderiv ℝ c (read r x) d := by
    obtain ⟨c,V,hV,h0,hc,hn,hneigh,he,hl⟩ :=
      SmoothImage.local_equation _ _ (h.reg r) (hz r) (h.hidden r) (h.total r)
    exact ⟨c,⟨⟨h0,hc.of_le (by simp),hn,V,hV,he⟩,hc,hneigh⟩,hl (l r) (h.nz r) (h.left r)⟩
  choose c hc ha using hh
  choose a hne he using ha
  have hd (r : Row A B) := (hc r).2.1.differentiableAt (by simp)
  let D := fun r => (fderiv ℝ (c r) (read r x)).comp (read r)
  have hD : fderiv ℝ (equations c) x = ContinuousLinearMap.pi D :=
    ((hasFDerivAt_pi (φ := fun r => c r ∘ read r) (φ' := D)).mpr
      (fun r => (hd r).hasFDerivAt.comp x (read r).hasFDerivAt)).fderiv
  refine ⟨c,hc,contDiffAt_pi.mpr (fun r => (hc r).2.1.comp x (read r).contDiff.contDiffAt),?_⟩
  intro b
  obtain ⟨v,hv⟩ := spanning h (fun r => a r * b r)
  refine ⟨v,?_⟩
  rw [hD]
  funext r
  exact mul_left_cancel₀ (hne r) ((he r (read r v)).symm.trans (congrFun hv r))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem analytic_family (h : X → Image A B) (a : X) (z : X → Lift A B) (l : Covectors A B)
    (hh : ContDiffAt ℝ 1 h a) (hi : Function.Injective (fderiv ℝ h a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hc : ContinuousAt z a) (hv : ∀ᶠ u in 𝓝 a, ∀ r, compatible (read r (h u),z u r))
    (ht : Tests (h a) (z a) l) :
    ∃ c : Row A B → Pixel → ℝ, (∀ r, scalar (h a) (z a) r (c r)) ∧
      regularFamily c (h a) ∧ Defines h a (equations c) := by
  obtain ⟨c,hc',hg,hs⟩ := analytic_system ht hv.self_of_nhds
  refine ⟨c,hc',⟨hg,submersion_near hg hs⟩,chart_completion h a _ hh (hg.of_le (by simp)) hi hs ?_ ?_⟩
  · have hk : ∀ᶠ u in 𝓝 a, ∀ r, c r (read r (h u)) = 0 := by
      apply eventually_all.mpr
      intro r
      obtain ⟨V,hV,hE⟩ := (hc' r).1.2.2.2
      have h₁ := ((read r).continuous.continuousAt.comp hh.continuousAt).eventually hE
      have h₂ := (continuousAt_pi.mp hc r).preimage_mem_nhds hV
      filter_upwards [h₁,h₂,hv] with u he hu hv'
      exact he.mpr ⟨_,hu,hv' r⟩
    exact hk.mono fun u he => funext (he)
  · rw [finrank_pi]
    have := dimension (A := A) (B := B)
    omega

end OSG.SmoothImage
