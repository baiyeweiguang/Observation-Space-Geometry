import OSGFull.AxialBase
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial

def slope (p A a : ℝ) (z : (ℝ × ℝ) × ℝ) :=
  fderiv ℝ (surface p A a) z (0,1)

theorem slope_smooth (p A a : ℝ) (hp : 0 < p) (ha : a < 2) :
    ContDiff ℝ ω (slope p A a) :=
  ((surface_smooth p A a hp ha).fderiv_right (m := ω) (by simp)).clm_apply contDiff_const

theorem radial (p A a t s r : ℝ) (hp : 0 < p) (ha : a < 2) :
    slope p A a ((t,s),r) = deriv (loss p A a t s) r := by
  have hd := ((surface_smooth p A a hp ha).differentiable (by simp) ((t,s),r)).hasFDerivAt
  have he : HasDerivAt (loss p A a t s) (slope p A a ((t,s),r)) r :=
    (hd.comp r (hasFDerivAt_prodMk_right (t,s) r)).hasDerivAt
  exact he.deriv.symm

theorem slope_zero (p A a t r : ℝ) (hp : 0 < p) (ha : a < 2) :
    slope p A a ((t,0),r) = 2*A*(r-a) := by
  rw [radial p A a t 0 r hp ha]
  have he : loss p A a t 0 = fun x => A*(x-a)^2 := by funext; simp [loss]
  have hd := ((((hasDerivAt_id r).sub_const a).pow 2).const_mul A).deriv
  rw [he]
  change deriv (fun x => A * (id x - a)^2) r = _
  refine hd.trans ?_
  simp
  ring

theorem stationary_ift (p A a t : ℝ) (hp : 0 < p) (hA : 0 < A) (ha : a < 2) :
    IsContDiffImplicitAt ω (slope p A a) (fderiv ℝ (slope p A a) ((t,0),a)) ((t,0),a) := by
  have hs := (slope_smooth p A a hp ha).contDiffAt (x := ((t,0),a))
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd,hs,?_,by simp⟩
  have he := hd.comp a (hasFDerivAt_prodMk_right (t,0) a)
  have hf : HasFDerivAt (slope p A a ∘ (fun r => ((t,0),r)))
      ((2*A) • ContinuousLinearMap.id ℝ ℝ) a := by
    simp only [Function.comp_def,slope_zero _ _ _ _ _ hp ha]
    exact ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a).const_mul (2*A)
  rw [he.unique hf]
  have hn : 2*A ≠ 0 := by positivity
  constructor
  · intro x y h
    exact mul_left_cancel₀ hn h
  · intro y
    exact ⟨y/(2*A),mul_div_cancel₀ _ hn⟩

theorem stationary_branch (p A a t : ℝ) (hp : 0 < p) (hA : 0 < A) (ha : a < 2) :
    ∃ g : ℝ × ℝ → ℝ, g (t,0) = a ∧ ContDiffAt ℝ ω g (t,0) ∧
      ∀ᶠ z in 𝓝 ((t,0),a), slope p A a z = 0 → g z.1 = z.2 := by
  have h := stationary_ift p A a t hp hA ha
  have h0 : slope p A a ((t,0),a) = 0 := by rw [slope_zero _ _ _ _ _ hp ha];ring
  let g := h.implicitFunction
  have hu : ∀ᶠ z in 𝓝 ((t,0),a), slope p A a z = 0 → g z.1 = z.2 := by
    have he : ∀ᶠ z in 𝓝 ((t,0),a),
        h.implicitFunctionData.implicitFunction z.1 (slope p A a z) = z :=
      h.implicitFunctionData.implicitFunction_apply_image
    filter_upwards [he] with z hz hzero
    unfold g
    rw [h.implicitFunction_def]
    change (h.implicitFunctionData.implicitFunction z.1 (slope p A a ((t,0),a))).2 = z.2
    rw [h0.trans hzero.symm,hz]
  exact ⟨g,hu.self_of_nhds h0,h.contDiffAt_implicitFunction,hu⟩

end OSG.Axial
