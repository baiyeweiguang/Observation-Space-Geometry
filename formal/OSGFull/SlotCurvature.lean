import OSGFull.NormalImplicit
import OSGFull.TrainLatent
import OSGFull.RefRankStationary
import OSGFull.LegRank
open Set Filter OSG.Train OSG.Normal OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]

theorem two_le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)

def charge (a : ℝ) (p x : Camera) := a * (x ⬝ᵥ x) + p ⬝ᵥ x
def penalty (A : I → ℝ) (p x : Pose I) := ∑ i, charge (A i) (p i) (x i)
def dual (F : Pose I → ℝ) (S : Boxes I) (A : I → ℝ) (p : Pose I) :=
  sSup ((fun x => F x - penalty A p x) '' box S)

theorem charge_smooth (A : ℝ) : ContDiff ℝ ∞ (Function.uncurry (charge A)) := by
  unfold Function.uncurry charge dotProduct
  fun_prop

theorem penalty_smooth (A : I → ℝ) : ContDiff ℝ ∞ (Function.uncurry (penalty A)) := by
  unfold Function.uncurry penalty charge dotProduct
  fun_prop

theorem fixed_smooth (A : I → ℝ) (p : Pose I) : ContDiff ℝ ∞ (penalty A p) :=
  (penalty_smooth A).comp (f := fun x => (p,x)) (by fun_prop)

theorem penalty_first (A : I → ℝ) (p x v : Pose I) :
    fderiv ℝ (penalty A p) x v =
      ∑ i, ∑ k, (2*A i*x i k + p i k)*v i k := by
  apply (at_rate ((fixed_smooth A p).differentiable (by simp) x) v).unique
  simp only [penalty,charge,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro k _
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (along_rate x v) i) k
  have hh := ((h.fun_mul h).const_mul (A i)).add (h.const_mul (p i k))
  rw [along_zero] at hh
  convert hh using 1
  ring

theorem penalty_zero (A : I → ℝ) : fderiv ℝ (penalty A 0) 0 = 0 := by
  ext v
  simp [penalty_first]

theorem penalty_second (A : I → ℝ) (p x v w : Pose I) :
    second (penalty A p) x v w = ∑ i, ∑ k, 2*A i*v i k*w i k := by
  have h : ContDiffAt ℝ 2 (penalty A p) x := (fixed_smooth A p).contDiffAt.of_le two_le
  apply (second_rate h v w).unique
  simp only [penalty_first]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro k _
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (along_rate x v) i) k
  exact ((h.const_mul (2*A i)).add_const (p i k)).mul_const (w i k)

theorem norm_sq_le (v : Pose I) : ‖v‖^2 ≤ ∑ i, ∑ k, v i k ^ 2 := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro k
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (Finset.single_le_sum (f := fun k => v i k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, v i k ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i))

theorem penalty_positive {B : ℝ} (hb : 0 < B) {A : I → ℝ} (ha : ∀ i, B ≤ A i)
    (p x v : Pose I) (hv : v ≠ 0) :
    B * ‖v‖ ^ 2 < second (penalty A p) x v v := by
  rw [penalty_second]
  calc
    _ < 2*B * ‖v‖ ^ 2 := by nlinarith [mul_pos hb (pow_pos (norm_pos_iff.mpr hv) 2)]
    _ ≤ 2*B * (∑ i, ∑ k, v i k ^ 2) := mul_le_mul_of_nonneg_left (norm_sq_le _) (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [mul_assoc (2*A i),← sq]
      exact mul_le_mul_of_nonneg_right (by gcongr;exact ha i) (sq_nonneg _)

end OSG.Slot
