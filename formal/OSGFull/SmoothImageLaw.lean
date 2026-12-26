import OSGFull.SmoothImageFamily
import OSGFull.VisibleLaw
open Matrix Module OSG.Four OSG.LocalFamily OSG.Visible Filter ObsGeom
open scoped Topology ContDiff
noncomputable section
namespace OSG.SmoothImage
variable {A B : Type} [Fintype A] [Fintype B]

theorem analytic_branch {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (s : X → Model A B) (a : X) (l : Covectors A B)
    (hs : ContDiffAt ℝ 1 s a) (hi : Function.Injective (fderiv ℝ s a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ᶠ x in 𝓝 a, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = P (s a) (.inl 0) 2)
    (hp : valid (samples (s a)))
    (ht : Tests (picture (samples (s a))) (cropAll (logZ (samples (s a)))) l) :
    let q := samples ∘ s
    let h := picture ∘ q
    Function.Injective (fderiv ℝ h a) ∧
    ∃ c : Row A B → Pixel → ℝ, (∀ r, scalar (h a) (cropAll (logZ (q a))) r (c r)) ∧
      regularFamily c (h a) ∧ Defines h a (equations c) := by
  let q := samples ∘ s
  have hq : ContDiffAt ℝ 1 q a := smooth_samples.contDiffAt.comp a hs
  have hv := visibility hq.continuousAt hp
  have hc : ∀ᶠ x in 𝓝 a, ∀ r, compatible (read r (picture (q x)),crop r (logZ (q x))) := by
    filter_upwards [hf,hv] with x hx hv'
    exact consistent hx.2.1 hv'
  have hh := (LocalFamily.branch s a l hs hi dim hf hp ht).1
  refine ⟨hh,analytic_family (picture ∘ q) a (fun x => cropAll (logZ (q x))) l
    ((projection hp).1.comp a hq) hh dim ?_ hc ht⟩
  have hlog : ContinuousAt (logZ ∘ q) a := (ContDiffAt.comp a ((projection hp).2) hq).continuousAt
  exact continuousAt_pi.mpr fun r => (crop r).continuous.continuousAt.comp (f := logZ ∘ q) hlog

def conclusion (s : Model A B) :=
  let q := samples ∘ chartAtModel s
  let h := picture ∘ q
  Function.Injective (fderiv ℝ h 0) ∧
    ∃ c : Row A B → Pixel → ℝ, (∀ r, scalar (h 0) (cropAll (logZ (q 0))) r (c r)) ∧
      regularFamily c (h 0) ∧ Defines h 0 (equations c)

theorem analytic_chart (s : Model A B) (hf : fixed s) (hc : calibrated s)
    (hp : valid (samples s)) (ht : ∀ i, check i s ≠ 0) :
    conclusion s := by
  unfold conclusion
  obtain ⟨l,hl⟩ := checked hp hc ht
  apply analytic_branch (chartAtModel s) 0 l (chart_smooth s).contDiffAt (chart_immersive hc) params_dim
  · rw [chart_center]
    exact Eventually.of_forall (chart_gauge hf hc)
  · rwa [chart_center]
  · rwa [chart_center]

theorem generic_analytic (s : Model A B) (hs : Good s) (V : Set (Model A B)) (hv : V ∈ 𝓝 s) :
    ∃ a ∈ V, Good a ∧ tests a ∧ conclusion a ∧
      ∀ᶠ b in 𝓝 a, Good b → tests b ∧ conclusion b := by
  obtain ⟨a,ha,hg,ht⟩ := dense_of_witness all_checks hs hv
  refine ⟨a,ha,hg,ht,analytic_chart a hg.1 hg.2.1 hg.2.2.1 ht,?_⟩
  filter_upwards [near_tests hg ht] with b hb h
  exact ⟨hb,analytic_chart b h.1 h.2.1 h.2.2.1 hb⟩

theorem smooth_law :
    Fintype.card (Row A B) + 6*Fintype.card (Camera A) + 3*Fintype.card (Point B) =
      2*Fintype.card (Camera A)*Fintype.card (Point B) + 7 ∧
    (∀ s : Model A B, Good s → tests s → conclusion s) ∧
    (∀ s : Model A B, Good s → ∀ V ∈ 𝓝 s,
      ∃ a ∈ V, Good a ∧ ∀ᶠ b in 𝓝 a, Good b → tests b ∧ conclusion b) := by
  refine ⟨?_,fun s hs ht => analytic_chart s hs.1 hs.2.1 hs.2.2.1 ht,?_⟩
  · rw [dimension]
    simp [Image,Spot]
    ring
  intro s hs V hv
  obtain ⟨a,ha,hg,_,_,hn⟩ := generic_analytic s hs V hv
  exact ⟨a,ha,hg,hn⟩

end OSG.SmoothImage
