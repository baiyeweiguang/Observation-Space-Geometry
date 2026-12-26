import OSGFull.Covariant
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

def gamma (f : X n → X m) (x d : X n) :=
  ((J f x)ᵀ * J f x)⁻¹ * (J f x)ᵀ * DJ f x d

theorem second_split (f : X n → X m) (x d : X n) (s : X m) :
    Path.hessian (J f x) (K f x) s *ᵥ d =
    (J f x)ᵀ *ᵥ (J f x *ᵥ d) + (DJ f x d)ᵀ *ᵥ s := by
  funext i
  simp only [Path.hessian,DJ,Pi.add_apply,mulVec,dotProduct,of_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem symmetric_tangent (U : Matrix m n ℝ) : (tangent U)ᵀ = tangent U := by
  simp only [tangent,transpose_mul,transpose_nonsing_inv,transpose_transpose,Matrix.mul_assoc]

theorem normal_dual (U : Matrix m n ℝ) (s w : X m) :
    perp U s ⬝ᵥ w = s ⬝ᵥ perp U w := by
  rw [perp,perp,dotProduct_sub,sub_dotProduct,dotProduct_mulVec,← mulVec_transpose,
    symmetric_tangent]

theorem connection_subtraction (f : X n → X m) (y v : X m) (x d : X n) (t : ℝ) :
    A f y v (t,x) *ᵥ d - (gamma f x d)ᵀ *ᵥ G f y v (t,x) =
      covH f y v t x *ᵥ d := by
  have h : (gamma f x d)ᵀ * (J f x)ᵀ = (DJ f x d)ᵀ * tangent (J f x) := by
    simp only [gamma,tangent,transpose_mul,transpose_nonsing_inv,transpose_transpose,Matrix.mul_assoc]
  change Path.hessian (J f x) (K f x) (residual f y v t x) *ᵥ d -
    (gamma f x d)ᵀ *ᵥ ((J f x)ᵀ *ᵥ residual f y v t x) = _
  rw [covH,second_split,second_split,mulVec_mulVec _ (gamma f x d)ᵀ,h,
    ← mulVec_mulVec,perp,mulVec_sub,add_sub_assoc]

theorem fundamental_form (f : X n → X m) (y v : X m) (x d u : X n) (t : ℝ)
    (hi : Function.Injective (J f x).mulVec) :
    u ⬝ᵥ covH f y v t x *ᵥ d = (J f x *ᵥ u) ⬝ᵥ (J f x *ᵥ d) +
      perp (J f x) (residual f y v t x) ⬝ᵥ perp (J f x) (DJ f x d *ᵥ u) := by
  have hp (s w : X m) : perp (J f x) s ⬝ᵥ tangent (J f x) *ᵥ w = 0 := by
    rw [tangent,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      normal_kernel _ _ hi,zero_dotProduct]
  rw [covH,second_split,dotProduct_add,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  congr 1
  let q := perp (J f x) (residual f y v t x)
  change u ⬝ᵥ _ = q ⬝ᵥ (DJ f x d *ᵥ u - _)
  rw [dotProduct_sub,hp,sub_zero,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,
    dotProduct_comm]

theorem covariant_rate {f : X n → X m} {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : HasDerivAt x d t) (y v : X m) :
    deriv (fun r => G f y v (r,x r)) t - (gamma f (x t) d)ᵀ *ᵥ G f y v (t,x t) =
      covH f y v t (x t) *ᵥ d - b f v (x t) := by
  have h : HasDerivAt (fun r => G f y v (r,x r)) (A f y v (t,x t) *ᵥ d - b f v (x t)) t :=
    hasDerivAt_pi.mpr (law₂ hf hx y v)
  rw [h.deriv,sub_right_comm,connection_subtraction]
end OSG.Flow
