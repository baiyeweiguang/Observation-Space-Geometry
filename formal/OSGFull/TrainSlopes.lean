import OSGFull.TrainBase
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def bill (A : ℝ) (p : Camera) (x : Camera) : ℝ :=
  ∑ d, (A * x d ^ 2 + p d * x d)

theorem bill_cont (A : ℝ) (p : Camera) : Continuous (bill A p) := by
  unfold bill
  fun_prop

theorem scalar_major (L p g x y δ : ℝ)
    (h : (p - (g - 2*(L+1)*x)) ^ 2 ≤ δ) :
    g * (y-x) + L * (y-x)^2 ≤
      ((L+1)*y^2 + p*y) - ((L+1)*x^2 + p*x) + δ := by
  nlinarith [sq_nonneg (2*(y-x) + (p - (g - 2*(L+1)*x)))]

variable [Fintype I]

theorem norm_sum (x : Pose I) : ‖x‖ ^ 2 ≤ ∑ i, ∑ d, x i d ^ 2 := by
  have hn : 0 ≤ ∑ i, ∑ d, x i d ^ 2 := by positivity
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro d
  apply (Real.le_sqrt (norm_nonneg _) hn).mpr
  rw [Real.norm_eq_abs,sq_abs]
  apply le_trans _ (Finset.single_le_sum (f := fun j => ∑ a, x j a ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun a => x i a ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ d)

variable [DecidableEq I]
omit [Fintype I] in
def atom (i : I) (d : DOF) : Pose I :=
  fun j a => if j = i ∧ a = d then 1 else 0

theorem directions (G : Pose I →L[ℝ] ℝ) (x : Pose I) :
    G x = ∑ i, ∑ d, G (atom i d) * x i d := by
  have he : ∑ i, ∑ d, x i d • atom i d = x := by
    funext j a
    simp [Finset.sum_apply,atom,ite_and]
  calc
    _ = G (∑ i, ∑ d, x i d • atom i d) := congrArg G he.symm
    _ = _ := by simp [map_sum,mul_comm]

def slope (L : ℝ) (G : Pose I →L[ℝ] ℝ) (x : Pose I) (i : I) : Camera :=
  fun d => G (atom i d) - 2*(L+1)*x i d

theorem slope_major (L δ : ℝ) (hL : 0 < L)
    (G : Pose I →L[ℝ] ℝ) (x y p : Pose I)
    (h : ∀ i d, (p i d - slope L G x i d) ^ 2 ≤ δ) :
    G (y-x) + L * ‖y-x‖ ^ 2 ≤
      (∑ i, bill (L+1) (p i) (y i)) - (∑ i, bill (L+1) (p i) (x i)) +
      (Fintype.card I : ℝ) * (6*δ) := by
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (norm_sum (y-x)) hL.le) _)
  have he : (Fintype.card I : ℝ) * (6*δ) = ∑ _i : I, ∑ _d : DOF, δ := by
    simp [DOF]
  rw [he,directions,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [bill,bill,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => scalar_major L (p i d) (G (atom i d)) (x i d) (y i d) δ (h i d)

end OSG.Train
