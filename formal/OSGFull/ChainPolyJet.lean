import OSGFull.ChainPolyTaylor
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
open Filter Asymptotics MvPolynomial Finset
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev V (ι : Type) := ι → ℝ
abbrev Poly (ι : Type) := MvPolynomial ι ℝ

def rad (a x : V ι) := ∑ i, (x i-a i)^2
def radiusPoly (a : V ι) : Poly ι := ∑ i, (X i-C (a i))^2
def linPoly (a : V ι) (L : V ι →L[ℝ] ℝ) : Poly ι :=
  ∑ i, (X i-C (a i))*C (L (Pi.single i 1))
def jetPoly (f : V ι → ℝ) (a : V ι) : Poly ι := C (f a) + linPoly a (fderiv ℝ f a) +
  C (1/2:ℝ)*(∑ i, (X i-C (a i))*linPoly a (second f a (Pi.single i 1)))

omit [DecidableEq ι] in
theorem radius_eval (a x : V ι) : eval x (radiusPoly a) = rad a x := by
  simp [radiusPoly,rad]

theorem expansion (v : V ι) (L : V ι →L[ℝ] ℝ) :
    ∑ i, v i * L (Pi.single i 1) = L v := by
  have h : ∑ i, v i • (Pi.single i 1 : V ι) = v := by
    funext j
    simp [sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L h

theorem lin_eval (a x : V ι) (L : V ι →L[ℝ] ℝ) :
    eval x (linPoly a L) = L (x-a) := by
  simp only [linPoly,map_sum,map_mul,map_sub (eval x),eval_X,eval_C]
  exact expansion (x-a) L

theorem jet_eval (f : V ι → ℝ) (a x : V ι) : eval x (jetPoly f a) = jet f a x := by
  simp only [jetPoly,map_add,map_sum,map_mul,map_sub (eval x),eval_X,eval_C,lin_eval,jet]
  congr 2
  exact expansion (x-a) ((second f a).flip (x-a))

omit [DecidableEq ι] in
theorem radius_nonneg (a x : V ι) : 0 ≤ rad a x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem norm_radius (a x : V ι) : ‖x-a‖^2 ≤ rad a x := by
  apply (Real.le_sqrt (norm_nonneg _) (radius_nonneg a x)).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (radius_nonneg a x)).mpr
  rw [Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  exact single_le_sum (f := fun j => (x j-a j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

end OSG.ChainPoly
