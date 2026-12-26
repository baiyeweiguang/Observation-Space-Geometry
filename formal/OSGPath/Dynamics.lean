import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Matrix Filter Set
open scoped Topology
namespace OSG.Path
variable {m n : Type} [Fintype m] [Fintype n]

def residual (z : ℝ → m → ℝ) (y v : m → ℝ) (t : ℝ) (j : m) :=
  z t j - (y j + t * v j)
def grad (J : ℝ → Matrix m n ℝ) (z : ℝ → m → ℝ) (y v : m → ℝ) (t : ℝ) :=
  (J t)ᵀ *ᵥ residual z y v t
def hessian (J : Matrix m n ℝ) (K : m → Matrix n n ℝ) (s : m → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i l => ∑ j, (J j i * J j l + s j * K j i l)
def finalLoss (z : ℝ → m → ℝ) (y v : m → ℝ) (t : ℝ) :=
  ∑ j, (z t j - (y j + v j)) ^ 2 / 2

/-- Differentiate each observation and each Jacobian row along the given path.
The two chain rules are inputs. No stationarity is assumed. -/
theorem dynamics (J : ℝ → Matrix m n ℝ) (z : ℝ → m → ℝ) (y v : m → ℝ)
    (K : m → Matrix n n ℝ) (t : ℝ) (d : n → ℝ)
    (hz : ∀ j, HasDerivAt (fun u => z u j) ((J t *ᵥ d) j) t)
    (hJ : ∀ j i, HasDerivAt (fun u => J u j i) ((K j *ᵥ d) i) t) (i : n) :
    HasDerivAt (fun u => grad J z y v u i)
      ((hessian (J t) K (residual z y v t) *ᵥ d) i - ((J t)ᵀ *ᵥ v) i) t := by
  have hr (j : m) : HasDerivAt (fun u => residual z y v u j) ((J t *ᵥ d) j - v j) t := by
    simpa only [residual, one_mul, zero_add] using
      (hz j).fun_sub ((hasDerivAt_const t (y j)).fun_add ((hasDerivAt_id' t).mul_const (v j)))
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hJ j i).fun_mul (hr j))
  have he : (∑ j, ((K j *ᵥ d) i * residual z y v t j +
      J t j i * ((J t *ᵥ d) j - v j))) =
      (hessian (J t) K (residual z y v t) *ᵥ d) i - ((J t)ᵀ *ᵥ v) i := by
    simp only [hessian, mulVec, dotProduct, of_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := n)) (t := Finset.univ (α := m)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, ← add_sub_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [← he]
  exact h

theorem velocity (J : ℝ → Matrix m n ℝ) (z : ℝ → m → ℝ) (y v : m → ℝ)
    (K : m → Matrix n n ℝ) (t : ℝ) (d : n → ℝ)
    (hz : ∀ j, HasDerivAt (fun u => z u j) ((J t *ᵥ d) j) t)
    (hJ : ∀ j i, HasDerivAt (fun u => J u j i) ((K j *ᵥ d) i) t)
    (hs : ∀ᶠ u in 𝓝 t, grad J z y v u = 0) :
    hessian (J t) K (residual z y v t) *ᵥ d = (J t)ᵀ *ᵥ v := by
  funext i
  have h0 : HasDerivAt (fun u => grad J z y v u i) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hs.mono fun _ hu => congrFun hu i)
  exact sub_eq_zero.mp ((dynamics J z y v K t d hz hJ i).unique h0)

/-- The objective is measured at the final target even for t < 1. -/
theorem final_derivative (J : ℝ → Matrix m n ℝ) (z : ℝ → m → ℝ) (y v : m → ℝ)
    (t : ℝ) (d : n → ℝ) (hz : ∀ j, HasDerivAt (fun u => z u j) ((J t *ᵥ d) j) t) :
    HasDerivAt (finalLoss z y v) (grad J z y v t ⬝ᵥ d -
      (1-t) * (((J t)ᵀ *ᵥ v) ⬝ᵥ d)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (((hz j).sub_const (y j + v j)).pow 2).div_const 2)
  unfold finalLoss
  convert h using 1
  simp only [grad, mulVec_transpose, ← dotProduct_mulVec]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, residual]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem branch_rate (J : ℝ → Matrix m n ℝ) (z : ℝ → m → ℝ) (y v : m → ℝ)
    (K : m → Matrix n n ℝ) (t : ℝ) (d : n → ℝ)
    (hz : ∀ j, HasDerivAt (fun u => z u j) ((J t *ᵥ d) j) t)
    (hJ : ∀ j i, HasDerivAt (fun u => J u j i) ((K j *ᵥ d) i) t)
    (hs : ∀ᶠ u in 𝓝 t, grad J z y v u = 0) :
    HasDerivAt (finalLoss z y v)
      (-((1-t) * (d ⬝ᵥ hessian (J t) K (residual z y v t) *ᵥ d))) t := by
  have h := final_derivative J z y v t d hz
  rw [hs.self_of_nhds, zero_dotProduct, zero_sub,
    ← velocity J z y v K t d hz hJ hs, dotProduct_comm] at h
  exact h

theorem descent (L : ℝ → ℝ) (A : ℝ → Matrix n n ℝ) (d : ℝ → n → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt L (-((1-t) * (d t ⬝ᵥ A t *ᵥ d t))) t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, (A t).PosSemidef) : AntitoneOn L (Icc (0:ℝ) 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ht'.2)
    (by simpa using (hp t ht').dotProduct_mulVec_nonneg (d t)))

/-- Primitive form of the fundamental theorem, on a compact segment. -/
theorem primitive (f F r : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (r t) t)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (r t) t) :
    f 1 - f 0 = F 1 - F 0 := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => f u - F u) 0 t := by
    simpa only [sub_self] using (hf t ht).fun_sub (hF t ht)
  have e := constant_of_has_deriv_right_zero
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (mem_Icc_of_Ico ht)).hasDerivWithinAt) 1
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  linarith

theorem feedback (g e F : ℝ → ℝ) (k : ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (-k * g t + e t) t)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (Real.exp (k*t) * e t) t) :
    Real.exp k * g 1 - g 0 = F 1 - F 0 := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => Real.exp (k*u) * g u) (Real.exp (k*t) * e t) t := by
    convert (((hasDerivAt_id' t).const_mul k).exp.fun_mul (hg t ht)) using 1
    ring
  simpa using primitive _ _ _ h hF

theorem model_error (A B : Matrix n n ℝ) (d b g e : n → ℝ) (k : ℝ)
    (h : B *ᵥ d = b - k • g + e) :
    A *ᵥ d - b = -(k • g) + (e + (A-B) *ᵥ d) := by
  rw [Matrix.sub_mulVec, h]
  abel
end OSG.Path

