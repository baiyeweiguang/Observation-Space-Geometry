import Mathlib.Analysis.Calculus.Deriv.Prod
import OSGPath.Second
import OSGPath.Private
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem curve_acceleration (f : X n → X m) (x : ℝ → X n)
    (hf : ContDiffAt ℝ 4 f (x 0))
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ x t)
    (ha : DifferentiableAt ℝ (deriv x) 0) :
    deriv (deriv (f ∘ x)) 0 =
      J f (x 0) *ᵥ deriv (deriv x) 0 + DJ f (x 0) (deriv x 0) *ᵥ deriv x 0 := by
  let j := fun t => J f (x t)
  have hh := hx.self_of_nhds
  have h := (chains hf hh.hasDerivAt).2
  have he : deriv (f ∘ x) =ᶠ[𝓝 0] fun t => j t *ᵥ deriv x t := by
    filter_upwards [hx,hh.continuousAt.eventually (hf.eventually (by norm_num))] with t ht hft
    exact (hasDerivAt_pi.mpr (chains hft ht.hasDerivAt).1).deriv
  rw [he.deriv_eq]
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro l
  have hxd (i : n) : HasDerivAt (fun u => deriv x u i) (deriv (deriv x) 0 i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 ha.hasDerivAt
  rw [add_comm]
  exact Curvature.pairing (fun t => j t l) (deriv x) _ _ 0 (h l) hxd

theorem normal_acceleration [DecidableEq m] (f : X n → X m) (x : ℝ → X n)
    (hf : ContDiffAt ℝ 4 f (x 0)) (hr : ((J f (x 0))ᵀ * J f (x 0)).PosDef)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ x t)
    (ha : DifferentiableAt ℝ (deriv x) 0) :
    let L := J f (x 0)
    let N := 1 - L * (Lᵀ * L)⁻¹ * Lᵀ
    Nᵀ = N ∧ N * N = N ∧ (∀ u, N *ᵥ u = u ↔ Lᵀ *ᵥ u = 0) ∧
      N *ᵥ deriv (deriv (f ∘ x)) 0 =
      N *ᵥ (DJ f (x 0) (deriv x 0) *ᵥ deriv x 0) := by
  let L := J f (x 0)
  let H := Lᵀ * L
  let P := L * H⁻¹ * Lᵀ
  have hi : H⁻¹ * H = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hr.isUnit)
  have hs : (H⁻¹)ᵀ = H⁻¹ := by simpa using hr.inv.isHermitian.eq
  obtain ⟨hp,hj,hq⟩ := Curvature.projected L H⁻¹ hi hs
  have he : (1-P)*L = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hj,sub_self]
  have hn : (1-P)ᵀ = 1-P := by rw [transpose_sub,transpose_one,hp]
  refine ⟨hn,?_,?_,?_⟩
  · change (1-P)*(1-P) = 1-P
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hq,sub_self,sub_zero]
  · intro u
    constructor
    · intro hu
      have hh : Lᵀ * (1-P) = 0 := by
        simpa only [transpose_mul,hn,transpose_zero] using congrArg Matrix.transpose he
      exact (congrArg Lᵀ.mulVec hu.symm).trans (by rw [mulVec_mulVec,hh,zero_mulVec])
    · intro hu
      change (1-P) *ᵥ u = u
      rw [Matrix.sub_mulVec,one_mulVec,show P = L * H⁻¹ * Lᵀ from rfl,← mulVec_mulVec,hu,
        mulVec_zero,sub_zero]
  · rw [curve_acceleration f x hf hx ha,mulVec_add,mulVec_mulVec,he,zero_mulVec,zero_add]
end OSG.Flow
