import OSGFull.Connection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem second_derivative {f : X n → X m} {x : X n} (hf : ContDiffAt ℝ 2 f x)
    (d u : X n) (j : m) :
    (DJ f x d *ᵥ u) j = fderiv ℝ (fderiv ℝ (fun z => f z j)) x d u := by
  let g := fun z => f z j
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_pi.mp hf j
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (DJ f x d) j = row (fderiv ℝ (fderiv ℝ g) x d) 0 := by
    funext i
    change row (fun z => (fderiv ℝ g z) (Pi.single i 1)) x ⬝ᵥ d = _
    have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1:ℝ)) x (𝕜 := ℝ))
    rw [row_dot,h.fderiv,row,(fderiv ℝ (fderiv ℝ g) x d).fderiv]
    simp
  change (DJ f x d) j ⬝ᵥ u = _
  rw [he,row_dot,(fderiv ℝ (fderiv ℝ g) x d).fderiv]

theorem torsion_free {f : X n → X m} {x : X n} (hf : ContDiffAt ℝ 2 f x)
    (d u : X n) : gamma f x d *ᵥ u = gamma f x u *ᵥ d := by
  have he : DJ f x d *ᵥ u = DJ f x u *ᵥ d := by
    funext j
    rw [second_derivative hf, second_derivative hf]
    exact (contDiffAt_pi.mp hf j).isSymmSndFDerivAt (by simp) d u
  simp only [gamma,← mulVec_mulVec,he]

theorem metric_pair {f : X n → X m} {x : X n} (hi : Function.Injective (J f x).mulVec)
    (d u w : X n) :
    (DJ f x d *ᵥ u) ⬝ᵥ J f x *ᵥ w =
      (J f x *ᵥ gamma f x d *ᵥ u) ⬝ᵥ J f x *ᵥ w := by
  have h := normal_kernel _ (DJ f x d *ᵥ u) hi
  have hp : tangent (J f x) *ᵥ (DJ f x d *ᵥ u) = J f x *ᵥ gamma f x d *ᵥ u := by
    simp only [tangent,gamma,← mulVec_mulVec]
  rw [perp,hp,mulVec_sub,sub_eq_zero] at h
  rw [dotProduct_mulVec,← mulVec_transpose,h,mulVec_transpose,← dotProduct_mulVec]

theorem metric_compatibility {f : X n → X m} {x : ℝ → X n} {t : ℝ} {d : X n}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : HasDerivAt x d t)
    (hi : Function.Injective (J f (x t)).mulVec) (u w : X n) :
    HasDerivAt (fun r => (J f (x r) *ᵥ u) ⬝ᵥ J f (x r) *ᵥ w)
      ((J f (x t) *ᵥ gamma f (x t) d *ᵥ u) ⬝ᵥ J f (x t) *ᵥ w +
       (J f (x t) *ᵥ u) ⬝ᵥ J f (x t) *ᵥ gamma f (x t) d *ᵥ w) t := by
  have h (a : X n) (j : m) : HasDerivAt (fun r => (J f (x r) *ᵥ a) j)
      ((DJ f (x t) d *ᵥ a) j) t := by
    exact HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ => ((chains₂ hf hx).2 j i).mul_const (a i)
  rw [← metric_pair hi, dotProduct_comm (J f (x t) *ᵥ u),← metric_pair hi,
    dotProduct_comm (DJ f (x t) d *ᵥ w)]
  exact Curvature.pairing (fun r => J f (x r) *ᵥ u) (fun r => J f (x r) *ᵥ w) _ _ t (h u) (h w)
end OSG.Flow
