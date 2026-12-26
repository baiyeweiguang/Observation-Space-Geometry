import OSGFull.RefRankLeft
import OSGFull.RefRankPieces
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

theorem rectangle_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (h : ContDiffAt ℝ 2 f x) (v w : X)
    (hr : ∀ t u, f (along (along x v t) w u) - f (along x v t) =
      f (along x w u) - f x) : second f x v w = 0 := by
  have ht := (along_rate x v).continuousAt.tendsto
  rw [along_zero] at ht
  apply (second_rate h v w).unique
  apply (hasDerivAt_const (0:ℝ) (fderiv ℝ f x w)).congr_of_eventuallyEq
  filter_upwards [ht.eventually (h.eventually (by norm_num))] with t h'
  have h₁ := (at_rate (h'.differentiableAt (by norm_num)) w).sub_const (f (along x v t))
  have h₂ := (at_rate (h.differentiableAt (by norm_num)) w).sub_const (f x)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall (hr t)))

variable [DecidableEq K]

def unitMove (P : Type) (i : K) (d : DOF) : Params K × Points P := (basisVector i d,0)
def part (k : K) (p : Params K × Points P) : Train.Camera × Points P :=
  (fun d => p.1 (k,d),p.2)

theorem fixed_part (x : Params K × Points P) {k j : K} (h : k ≠ j) (e : DOF) (t : ℝ) :
    part k (along x (unitMove P j e) t) = part k x := by
  apply Prod.ext
  · funext d
    simp [part,along,unitMove,basisVector,h]
  · simp [part,along,unitMove]

omit [DecidableEq K] in
theorem joint_sum (s : Scene K P) (x : Params K × Points P) :
    joint s x = ∑ i, piece s i (part i x) :=
  piece_sum s (Function.curry x.1) x.2

theorem direct_zero {x : Params K × Points P} (h : ContDiffAt ℝ 2 (joint s) x)
    {i j : K} (hij : i ≠ j) (d e : DOF) :
    second (joint s) x (basisVector j e,0) (basisVector i d,0) = 0 := by
  apply rectangle_zero h (unitMove P j e) (unitMove P i d)
  intro t u
  simp only [joint_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hki : k = i
  · subst k
    rw [show along (along x (unitMove P j e) t) (unitMove P i d) u =
        along (along x (unitMove P i d) u) (unitMove P j e) t by
          simp only [along]; abel,
      fixed_part _ hij,fixed_part _ hij]
  rw [fixed_part _ hki,fixed_part _ hki,sub_self,sub_self]

end OSG.RefRank
