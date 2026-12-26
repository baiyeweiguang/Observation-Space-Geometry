import OSGFull.Chart
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem pullback_inverse (B R : Matrix n n ℝ) (h : IsUnit R) :
    R * (Rᵀ * B * R)⁻¹ * Rᵀ = B⁻¹ := by
  have ht : IsUnit Rᵀ.det := by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp h
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc R R⁻¹,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ ht,Matrix.mul_one]

theorem model_transport (B R : Matrix n n ℝ) (b : X n) (h : IsUnit R) :
    R *ᵥ (Rᵀ * B * R)⁻¹ *ᵥ (Rᵀ *ᵥ b) = B⁻¹ *ᵥ b ∧
    Rᵀ *ᵥ b ⬝ᵥ (Rᵀ * B * R)⁻¹ *ᵥ (Rᵀ *ᵥ b) = b ⬝ᵥ B⁻¹ *ᵥ b := by
  have he : R *ᵥ (Rᵀ * B * R)⁻¹ *ᵥ (Rᵀ *ᵥ b) = B⁻¹ *ᵥ b := by
    rw [mulVec_mulVec _ R, mulVec_mulVec, pullback_inverse B R h]
  exact ⟨he,by rw [mulVec_transpose,← dotProduct_mulVec,← mulVec_transpose,he]⟩

def tangent (U : Matrix m n ℝ) := U * (Uᵀ * U)⁻¹ * Uᵀ
def perp (U : Matrix m n ℝ) (s : X m) := s - tangent U *ᵥ s
def residual (f : X n → X m) (y v : X m) (t : ℝ) (x : X n) := f x - (y + t • v)
def covH (f : X n → X m) (y v : X m) (t : ℝ) (x : X n) :=
  Path.hessian (J f x) (K f x) (perp (J f x) (residual f y v t x))

theorem normal_kernel (U : Matrix m n ℝ) (s : X m) (hi : Function.Injective U.mulVec) :
    Uᵀ *ᵥ perp U s = 0 := by
  classical
  have hp : (Uᵀ * U).PosDef := by
    simpa using (Matrix.PosDef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same hi
  rw [perp,tangent,mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit),Matrix.one_mul,sub_self]

theorem tangent_chart (U : Matrix m n ℝ) (R : Matrix n n ℝ) (h : IsUnit R) :
    tangent (U*R) = tangent U := by
  rw [tangent,tangent,transpose_mul,← Matrix.mul_assoc _ U R,
    Matrix.mul_assoc Rᵀ Uᵀ U]
  have ht := pullback_inverse (Uᵀ * U) R h
  rw [← ht]
  simp only [Matrix.mul_assoc]

theorem covariant_chart {f : X n → X m} {ψ : X n → X n} {q : X n}
    (y v : X m) (t : ℝ) (hf : ContDiffAt ℝ 2 f (ψ q))
    (hp : ContDiffAt ℝ 2 ψ q) (hi : Function.Injective (J f (ψ q)).mulVec)
    (hr : IsUnit (J ψ q)) :
    covH (f ∘ ψ) y v t q = (J ψ q)ᵀ * covH f y v t (ψ q) * J ψ q := by
  let s := residual f y v t (ψ q)
  let u := perp (J f (ψ q)) s
  let z := f (ψ q) - u
  have hz : (fun j => f (ψ q) j - (z j + 0 * (0:X m) j)) = u := by
    funext i
    simp [z]
  have hg : G f z 0 (0,ψ q) = 0 := by
    simp only [G,hz]
    exact normal_kernel _ _ hi
  have e := chart_hessian z 0 0 hf hp hg
  simp only [A, Function.comp_apply,hz] at e
  have hpj : tangent (J (f ∘ ψ) q) = tangent (J f (ψ q)) := by
    rw [chart_J (hf.differentiableAt (by norm_num)) (hp.differentiableAt (by norm_num)),
      tangent_chart _ _ hr]
  simp only [covH,perp,hpj]
  exact e

theorem chart_transport {f : X n → X m} {ψ : X n → X n} {q : X n}
    (y v : X m) (t : ℝ) (hf : ContDiffAt ℝ 2 f (ψ q))
    (hp : ContDiffAt ℝ 2 ψ q) (hr : IsUnit (J ψ q)) (cov : Bool)
    (h : if cov then Function.Injective (J f (ψ q)).mulVec else G f y v (t,ψ q) = 0) :
    let R := J ψ q
    let B := if cov then covH f y v t (ψ q) else A f y v (t,ψ q)
    let c := b f v (ψ q)
    let U := if cov then covH (f ∘ ψ) y v t q else A (f ∘ ψ) y v (t,q)
    let d := b (f ∘ ψ) v q
    U = Rᵀ * B * R ∧ d = Rᵀ *ᵥ c ∧
      R *ᵥ U⁻¹ *ᵥ d = B⁻¹ *ᵥ c ∧ d ⬝ᵥ U⁻¹ *ᵥ d = c ⬝ᵥ B⁻¹ *ᵥ c := by
  have hb := (pullback_gradient (hf.differentiableAt (by norm_num))
    (hp.differentiableAt (by norm_num)) t y v).2
  cases cov
  · simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
    have he := chart_hessian y v t hf hp h
    refine ⟨he,hb,?_⟩
    rw [he,hb]
    exact model_transport _ _ _ hr
  · simp only [↓reduceIte] at h ⊢
    have he := covariant_chart y v t hf hp h hr
    refine ⟨he,hb,?_⟩
    rw [he,hb]
    exact model_transport _ _ _ hr
end OSG.Flow
