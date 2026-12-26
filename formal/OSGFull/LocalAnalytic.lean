import OSGFull.LocalMinors
import Mathlib.Analysis.Analytic.Uniqueness
open Matrix Module OSG.Four OSG.Border Filter ObsGeom Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem analytic_det {I : Type} [Fintype I] [DecidableEq I] (M : X → Matrix I I ℝ) (x : X)
    (h : ∀ i j, ContDiffAt ℝ ω (fun y => M y i j) x) :
    AnalyticAt ℝ (fun y => (M y).det) x := by
  classical
  let P (σ : Equiv.Perm I) (i : I) := fun y => M y (σ i) i
  let Q (σ : Equiv.Perm I) := fun y => (Equiv.Perm.sign σ : ℤ) * (∏ i, P σ i) y
  have hQ (σ : Equiv.Perm I) : AnalyticAt ℝ (Q σ) x := by
    have hp : AnalyticAt ℝ (∏ i, P σ i) x := Finset.analyticAt_prod _ fun i _ =>
      (h _ _).analyticAt
    exact analyticAt_const.mul hp
  have e : (fun y => (M y).det) = ∑ σ, Q σ := by
    funext y
    simp [Q,P,Finset.sum_apply,Finset.prod_apply,Matrix.det_apply']
  rw [e]
  exact Finset.analyticAt_sum _ (fun σ _ => hQ σ)

set_option maxHeartbeats 1000000 in
theorem analytic_shape : ContDiff ℝ ω shape := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [shape,code,off,cross_apply,dotProduct,Fin.sum_univ_succ] <;> fun_prop

theorem analytic_cloud (i : Fin 3) : ContDiff ℝ ω (fun a => cloud a i) := by
  refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
  fin_cases k <;> simp [cloud,liftRay] <;> fun_prop

theorem analytic_F : ContDiff ℝ ω F := by
  refine contDiff_pi.mpr fun k => ?_
  exact (contDiff_pi.mp (analytic_shape.comp (analytic_cloud 0)) (pair k).2).sub
    (contDiff_pi.mp (analytic_shape.comp (analytic_cloud (pair k).1.succ)) (pair k).2)

variable {A B : Type} [Fintype A] [Fintype B]
theorem analytic_projection {q : Space A B} (hp : valid q) :
    ContDiffAt ℝ ω picture q ∧ ContDiffAt ℝ ω logZ q := by
  constructor
  · refine contDiffAt_pi.mpr fun e => ?_
    exact ContDiffAt.div (f := fun p : Space A B => p (e.1,e.2.1) e.2.2.castSucc)
      (g := fun p => p (e.1,e.2.1) 2) (by fun_prop) (by fun_prop) (hp _).ne'
  · refine contDiffAt_pi.mpr fun e => ?_
    exact ContDiffAt.log (f := fun p : Space A B => p e 2) (by fun_prop) (hp e).ne'

def checkDet (g : Cell A B) (q : Space A B) := test (picture q) (cropAll (logZ q)) g
def checkArea (r : Row A B) (q : Space A B) :=
  let p := fun j => q (edgeOf r (0,j))
  areaSq (off p 0 1) (off p 0 2)

theorem analytic_test {q : Space A B} (hp : valid q) (g : Cell A B) :
    AnalyticAt ℝ (checkDet g) q := by
  apply analytic_det (fun p => LinearMap.toMatrix' (border (picture p) (cropAll (logZ p)) g))
  intro i j
  have h1 := (read ⟨g,i.1⟩).contDiff.contDiffAt.comp q (analytic_projection hp).1
  have h2 := (crop ⟨g,i.1⟩).contDiff.contDiffAt.comp q (analytic_projection hp).2
  let v : Aux g → ℝ := fun k => if k = j then 1 else 0
  let a : Pixel × Depth := (read ⟨g,i.1⟩ (put g v),fun t => v (i.1,t))
  have hd := (analytic_F.contDiffAt.fderiv_right (m := ω) (by simp)).comp q (h1.prodMk h2)
  have h := hd.clm_apply (contDiffAt_const (c := a))
  simp only [LinearMap.toMatrix'_apply]
  exact contDiffAt_pi.mp h i.2

theorem analytic_area (r : Row A B) : ContDiff ℝ ω (checkArea r) := by
  unfold checkArea areaSq off dotProduct
  fun_prop
end OSG.LocalFamily
