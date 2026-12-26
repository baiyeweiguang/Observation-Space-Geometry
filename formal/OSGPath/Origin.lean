import OSGPath.Second
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

omit [Fintype n] in
theorem at_origin (f : X n → X m) (x : X n) (v : X m) :
    G f (f x) v (0,x) = 0 ∧ A f (f x) v (0,x) = (J f x)ᵀ * J f x := by
  constructor
  · simp [G,show (fun _ : m => (0:ℝ)) = (0:X m) from rfl]
  · ext i j
    simp [A,Path.hessian,Matrix.mul_apply]

/-- From regular observation data to the geometric minimizer and the
stationary acceleration. Tangent and normal terms are characterized by
their pairings. No differentiated stationarity equation is an input. -/
theorem start (f : X n → X m) (x₀ : X n) (v : X m)
    (hf : ContDiffAt ℝ 4 f x₀) (hp : ((J f x₀)ᵀ * J f x₀).PosDef) :
    let L := J f x₀
    let H := Lᵀ * L
    let P := L * H⁻¹ * Lᵀ
    ∃ x : ℝ → X n, x 0 = x₀ ∧ ContDiffAt ℝ 3 x 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), G f (f x₀) v (t,x t) = 0) ∧
      (let d := deriv x 0
       let a := deriv (deriv x) 0
       let D := DJ f x₀ d
       let k := D *ᵥ d
       let c := -(H⁻¹ *ᵥ Lᵀ *ᵥ k)
       let s := L *ᵥ d - v
       H *ᵥ d = Lᵀ *ᵥ v ∧ L *ᵥ d = P *ᵥ v ∧
       Lᵀ *ᵥ (L *ᵥ c + k) = 0 ∧
       Lᵀ *ᵥ (L *ᵥ a + k) = -(2:ℝ) • (Dᵀ *ᵥ s) ∧
       L *ᵥ c + k = k - P *ᵥ k ∧
       (∀ u, L *ᵥ u ⬝ᵥ L *ᵥ (a-c) = -2 * (D *ᵥ u ⬝ᵥ s)) ∧
       (∀ w, (L *ᵥ c + k) ⬝ᵥ (L *ᵥ c + k) ≤ (L *ᵥ w + k) ⬝ᵥ (L *ᵥ w + k))) := by
  obtain ⟨hg,hA⟩ := at_origin f x₀ v
  obtain ⟨x,hx,hc,hs,_,hd,_⟩ := regular (a := (0,x₀)) hf (f x₀) v hg (by rwa [hA])
  change x 0 = x₀ at hx
  change ContDiffAt ℝ 3 x 0 at hc
  change ∀ᶠ t in 𝓝 (0:ℝ), G f (f x₀) v (t,x t) = 0 at hs
  rw [hA] at hd
  let L := J f x₀
  let H := Lᵀ * L
  let d := deriv x 0
  let a := deriv (deriv x) 0
  let D := DJ f x₀ d
  let k := D *ᵥ d
  let c := -(H⁻¹ *ᵥ Lᵀ *ᵥ k)
  have ha := acceleration (x := x) (f := f) v (by rwa [hx]) hc (by rwa [hx])
  simp only [hx] at ha
  have hh := (isUnit_iff_isUnit_det H).mp hp.isUnit
  have hpv : L *ᵥ d = (L * H⁻¹ * Lᵀ) *ᵥ v := by
    change H *ᵥ d = Lᵀ *ᵥ v at hd
    rw [← mulVec_mulVec,← hd,← mulVec_mulVec,mulVec_mulVec _ H⁻¹ H,
      nonsing_inv_mul H hh,one_mulVec]
  have hcn : Lᵀ *ᵥ (L *ᵥ c + k) = 0 := by
    rw [mulVec_add,mulVec_mulVec]
    change H *ᵥ (-(H⁻¹ *ᵥ Lᵀ *ᵥ k)) + Lᵀ *ᵥ k = 0
    rw [mulVec_neg,mulVec_mulVec _ H H⁻¹,mul_nonsing_inv H hh,one_mulVec,neg_add_cancel]
  refine ⟨x,hx,hc,hs,hd,hpv,hcn,ha,?_,(fun u => Curvature.shape L a c u k _ D ha hcn),?_⟩
  · change L *ᵥ c + k = k - (L * H⁻¹ * Lᵀ) *ᵥ k
    rw [← mulVec_mulVec,← mulVec_mulVec]
    unfold c
    rw [mulVec_neg]
    abel
  · intro w
    change (L *ᵥ c + k) ⬝ᵥ (L *ᵥ c + k) ≤ (L *ᵥ w + k) ⬝ᵥ (L *ᵥ w + k)
    rw [Curvature.split L w c k hcn]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
end OSG.Flow
