import OSGFull.WindowAssembly
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I E P W : Type} {D : Data I} [Fintype I] [Fintype P] [Fintype W] [DecidableEq W]

def prediction (m : Strip D E) (b s θ : ℝ) (ω u : E → V3) (init : V3) :=
  test (left m) (right m) m.σ (turns m ω) (advance m ω u init) b s θ

def passing (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ) :=
  ∀ j : W, ∀ (ω u : E → V3) (init : P → V3),
    0 ≤ ∑ p, if label p = j then prediction (m p) (b p) (s p) θ ω u (init p) else 0

def splitWeights (m : P → Strip D E) :=
  ∀ a : I → ℝ, ∑ p, splitCost (m p) a = ∑ i, a i

def transposeForce (m : P → Strip D E) (f : I → V3) :=
  ∀ y : I → V3, ∑ p, work (m p) y = ∑ i, f i ⬝ᵥ y i

def balance (m : P → Strip D E) :=
  ∀ ω u : E → V3, ∑ p, moment (m p) ω u = 0

omit [Fintype I] in
theorem restore (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (H : passing m label b s θ) (ω u : E → V3) (init : P → V3) :
    0 ≤ ∑ p, prediction (m p) (b p) (s p) θ ω u (init p) := by
  have h := sum_nonneg (s := univ) fun j _ => H j ω u init
  rw [sum_comm] at h
  simpa using h

theorem window_positive (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (hb : ∀ p, Bounds (m p) (b p) (s p) θ) (H : passing m label b s θ)
    (f : I → V3) (hs : splitWeights m) (hf : transposeForce m f) (he : balance m)
    (x : I → V3) (ω u : E → V3) (hv : ∀ p, valid (m p) x ω u)
    (hd : depth D x) (ha : ∀ e, len (ω e) ≤ θ) :
    0 ≤ (1-D.μ)*size (V D x)^2 + 2 * (∑ i, N D f i ⬝ᵥ V D x i) := by
  have h := (restore m label b s θ H ω u (fun p => x ((m p).slot 0))).trans
    (sum_le_sum fun p _ => (propagated _ _ _ _ (hv p) _ _ _ (hb p) ha).trans
      (strip_bound _ _ _ _ (hv p) hd))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hs,hf,he,mul_zero,sub_zero] at h
  simp only [stacked,adjoint]
  exact h

def energy (r : I → V3) := ∑ i, r i ⬝ᵥ r i

theorem gain (r n v : I → V3) (μ : ℝ) (hm : 0 < μ)
    (hp : 0 ≤ (1-μ)*size v^2 + 2 * (∑ i, n i ⬝ᵥ v i)) :
    energy r - energy (r+v) ≤ 2 * size (r-n) * size v - μ*size v^2 ∧
    2 * size (r-n) * size v - μ*size v^2 ≤ size (r-n)^2 / μ := by
  have hc : -(∑ i, (r-n) i ⬝ᵥ v i) ≤ size (r-n)*size v := by
    rw [← sum_neg_distrib]
    exact (sum_le_sum (fun i _ => (neg_le_abs _).trans (cauchy_abs _ _))).trans (cs _ _)
  have hv : size v^2 = energy v := by simp only [stacked,square,energy]
  have hh : energy (r+v) = energy r + 2 * (∑ i, r i ⬝ᵥ v i) + energy v := by
    simp only [energy,Pi.add_apply,add_dotProduct,dotProduct_add,sum_add_distrib,
      fun i => dotProduct_comm (v i) (r i)]
    ring
  constructor
  · rw [hh,← hv]
    simp only [Pi.sub_apply,sub_dotProduct,sum_sub_distrib] at hc
    linarith only [hc,hp]
  · apply (le_div_iff₀ hm).2
    linarith [sq_nonneg (size (r-n)-μ*size v)]

theorem window_test (m : P → Strip D E) (label : P → W) (b s : P → ℝ) (θ : ℝ)
    (hb : ∀ p, Bounds (m p) (b p) (s p) θ) (H : passing m label b s θ)
    (f : I → V3) (hs : splitWeights m) (hf : transposeForce m f) (he : balance m)
    (x : I → V3) (ω u : E → V3) (hv : ∀ p, valid (m p) x ω u)
    (hd : depth D x) (ha : ∀ e, len (ω e) ≤ θ) (r : I → V3) :
    let v := V D x
    let n := N D f
    energy r - energy (r+v) ≤ 2 * size (r-n) * size v - D.μ*size v^2 ∧
    2 * size (r-n) * size v - D.μ*size v^2 ≤ size (r-n)^2 / D.μ :=
  gain r _ _ _ D.positive (window_positive m label b s θ hb H f hs hf he x ω u hv hd ha)
end OSG.Window
