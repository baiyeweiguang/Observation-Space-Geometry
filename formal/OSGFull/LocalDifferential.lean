import OSGFull.LocalInteger
import OSGPath.Curvature
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily

theorem dot3_deriv {f g : ℝ → V3} {x y : V3}
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (scalar3 x (g 0) + scalar3 (f 0) y) 0 := by
  simpa only [dotProduct,Fin.sum_univ_three,scalar3] using
    Curvature.pairing f g x y 0 (hasDerivAt_pi.mp hf) (hasDerivAt_pi.mp hg)

theorem cross3_deriv {f g : ℝ → V3} {x y : V3}
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0) :
    HasDerivAt (fun t => f t ⨯₃ g t) (x ⨯₃ g 0 + f 0 ⨯₃ y) 0 := by
  have h (i j : Fin 3) := ((hasDerivAt_pi.mp hf i).fun_mul (hasDerivAt_pi.mp hg j)).sub
    ((hasDerivAt_pi.mp hf j).fun_mul (hasDerivAt_pi.mp hg i))
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · convert h 1 2 using 1
    simp [cross_apply]
    ring
  · convert h 2 0 using 1
    simp [cross_apply]
    ring
  · convert h 0 1 using 1
    simp [cross_apply]
    ring

theorem shape_deriv {f : ℝ → Cloud} {v : Cloud} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => shape (f t)) (shapeDiff (f 0) v) 0 := by
  have h (i : Fin 4) := (hasDerivAt_pi.mp hf i).sub (hasDerivAt_pi.mp hf 0)
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases k
  · exact dot3_deriv (h 1) (h 1)
  · exact dot3_deriv (h 1) (h 2)
  · exact dot3_deriv (h 2) (h 2)
  · exact dot3_deriv (h 1) (h 3)
  · exact dot3_deriv (h 2) (h 3)
  · exact dot3_deriv (cross3_deriv (h 1) (h 2)) (h 3)

def velocity (a w : Pixel × Depth) (i : Fin 3) : Cloud :=
  fun j => w.2 (i,j) • cloud a i j +
    cloud a i j 2 • ![w.1 (i,j) 0, w.1 (i,j) 1, 0]

theorem cloud_deriv (a w : Pixel × Depth) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => cloud (a + t • w) i) (velocity a w i) 0 := by
  have h (x y : ℝ) : HasDerivAt (fun t => x + t * y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
  refine hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
  have hz := (h (a.2 (i,j)) (w.2 (i,j))).exp
  have hp (l) := (h (a.1 (i,j) l) (w.1 (i,j) l)).fun_mul hz
  fin_cases k
  · convert hp 0 using 1
    simp [velocity,cloud,liftRay]
    ring
  · convert hp 1 using 1
    simp [velocity,cloud,liftRay]
    ring
  · convert hz using 1
    simp [velocity,cloud,liftRay]
    ring

theorem F_entry (a w : Pixel × Depth) (m : Fin 2) (l : Fin 6) :
    fderiv ℝ F a w (pair.symm (m,l)) =
      shapeDiff (cloud a 0) (velocity a w 0) l -
      shapeDiff (cloud a m.succ) (velocity a w m.succ) l := by
  have hp : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add a
  have h := (f_smooth.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) hp (by simp)
  have hc (i) := hasDerivAt_pi.mp (shape_deriv (cloud_deriv a w i)) l
  simp only [zero_smul,add_zero] at hc
  have e := hasDerivAt_pi.mp h (pair.symm (m,l))
  simp only [Function.comp_def,F,Equiv.apply_symm_apply] at e
  exact e.unique ((hc 0).sub (hc m.succ))

end OSG.LocalFamily
