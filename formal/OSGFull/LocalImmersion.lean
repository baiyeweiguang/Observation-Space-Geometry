import OSGFull.LocalSystem
import OSGFull.LocalCover
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type} [Fintype A] [Fintype B]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem depth_kernel (h : X → Image A B) (u : X → Edge A B → ℝ) (a : X)
    (l : Covectors A B) (hd : DifferentiableAt ℝ h a) (hu : DifferentiableAt ℝ u a)
    (hf : ∀ᶠ x in 𝓝 a, u x root = u a root)
    (hc : ∀ᶠ x in 𝓝 a, ∀ r, compatible (read r (h x),crop r (u x)))
    (ht : Tests (h a) (cropAll (u a)) l)
    (d : X) (hv : fderiv ℝ h a d = 0) : fderiv ℝ u a d = 0 := by
  let p : (Edge A B → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj root
  have hp := (p.hasFDerivAt.comp a hu.hasFDerivAt).unique
    ((hasFDerivAt_const (u a root) a (𝕜 := ℝ)).congr_of_eventuallyEq hf)
  refine propagation _ (fun r => ?_) (DFunLike.congr_fun hp d)
  have h1 := ((read r).hasFDerivAt.comp a hd.hasFDerivAt).prodMk
    ((crop r).hasFDerivAt.comp a hu.hasFDerivAt)
  let G := fun x => (read r (h x),crop r (u x))
  have h2 : ∀ᶠ x in 𝓝 a, F (G x) = 0 := by
    have hs : ContinuousAt G a := h1.continuousAt
    filter_upwards [hc,hs.eventually (regular_open (ht.reg r))] with x hx hx'
    exact (lift _ hx').mpr (hx r)
  have h3 := ((f_smooth.differentiable (by simp) (G a)).hasFDerivAt.comp a h1).unique
    ((hasFDerivAt_const (0:Depth) a (𝕜 := ℝ)).congr_of_eventuallyEq h2)
  have h4 := DFunLike.congr_fun h3 d
  change fderiv ℝ F (G a) (read r (fderiv ℝ h a d),crop r (fderiv ℝ u a d)) = 0 at h4
  rw [hv,map_zero] at h4
  exact depth_constant (ht.reg r) (hc.self_of_nhds r) (ht.hidden r) h4

abbrev Space (A B : Type) := Edge A B → V3

def picture (q : Space A B) : Image A B := fun e =>
  q (e.1,e.2.1) e.2.2.castSucc / q (e.1,e.2.1) 2
def logZ (q : Space A B) (e : Edge A B) := Real.log (q e 2)
def rebuild (x : Image A B × (Edge A B → ℝ)) : Space A B := fun e =>
  liftRay (x.1 (e.1,e.2,0)) (x.1 (e.1,e.2,1)) (Real.exp (x.2 e))
def valid (q : Space A B) := ∀ e, 0 < q e 2

theorem smooth_rebuild : ContDiff ℝ 1 (rebuild (A := A) (B := B)) := by
  refine contDiff_pi.mpr fun e => contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [rebuild,liftRay] <;> fun_prop

omit [Fintype A] [Fintype B] in
theorem recover {q : Space A B} (hp : valid q) : rebuild (picture q,logZ q) = q := by
  funext e
  simp only [rebuild,logZ,Real.exp_log (hp e)]
  exact ((ray_iff _ _ _ (hp e)).mp ⟨rfl,rfl⟩).symm

theorem projection {q : Space A B} (hp : valid q) :
    ContDiffAt ℝ 1 picture q ∧ ContDiffAt ℝ 1 logZ q := by
  constructor
  · refine contDiffAt_pi.mpr fun e => ?_
    exact ContDiffAt.div (f := fun p : Space A B => p (e.1,e.2.1) e.2.2.castSucc)
      (g := fun p => p (e.1,e.2.1) 2) (by fun_prop) (by fun_prop) (hp _).ne'
  · refine contDiffAt_pi.mpr fun e => ?_
    exact ContDiffAt.log (f := fun p : Space A B => p e 2) (by fun_prop) (hp e).ne'

theorem immersion (q : X → Space A B) (a : X) (l : Covectors A B)
    (hq : ContDiffAt ℝ 1 q a) (hi : Function.Injective (fderiv ℝ q a))
    (hp : ∀ᶠ x in 𝓝 a, valid (q x)) (hf : ∀ᶠ x in 𝓝 a, q x root 2 = q a root 2)
    (hc : ∀ᶠ x in 𝓝 a, ∀ r, compatible (read r (picture (q x)),crop r (logZ (q x))))
    (ht : Tests (picture (q a)) (cropAll (logZ (q a))) l) :
    Function.Injective (fderiv ℝ (picture ∘ q) a) := by
  obtain ⟨h1,h2⟩ := projection hp.self_of_nhds
  have h := (h1.comp a hq).differentiableAt le_rfl
  have u := (h2.comp a hq).differentiableAt le_rfl
  have h3 := h.hasFDerivAt.prodMk u.hasFDerivAt
  have h4 := ((smooth_rebuild.differentiable le_rfl _).hasFDerivAt.comp a h3).congr_of_eventuallyEq
    (f₁ := q) (hp.mono fun x hx => (recover hx).symm)
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (picture ∘ q) a).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hd
  change fderiv ℝ (picture ∘ q) a d = 0 at hd
  have hu := depth_kernel (picture ∘ q) (logZ ∘ q) a l h u
    (hf.mono fun x hx => congrArg Real.log hx) hc ht d hd
  apply hi
  rw [h4.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hd,hu,
    Prod.mk_zero_zero,map_zero,map_zero]
end OSG.LocalFamily
