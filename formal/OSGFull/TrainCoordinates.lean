import OSGFull.TrainLower
import OSGFull.RefRankEnvelope
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}

open OSG.RefRank (Params basisVector cutMatrix second)

theorem pull_second {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y → ℝ) (L : X →L[ℝ] Y)
    (x : X) (h : ContDiffAt ℝ 2 F (L x)) (v w : X) :
    second (F ∘ L) x v w = second F (L x) (L v) (L w) := by
  have hc := h.comp x L.contDiff.contDiffAt
  have ht := (RefRank.along_rate x v).continuousAt.tendsto
  rw [RefRank.along_zero] at ht
  have hh := ((L.continuous.tendsto x).comp ht).eventually (h.eventually (by norm_num))
  apply (RefRank.second_rate hc v w).unique
  apply (RefRank.second_rate h (L v) (L w)).congr_of_eventuallyEq
  filter_upwards [hh] with t h₁
  have he : L (RefRank.along x v t) = RefRank.along (L x) (L v) t := by
    simp [RefRank.along]
  rw [← he]
  exact DFunLike.congr_fun (((h₁.differentiableAt (by norm_num)).hasFDerivAt.comp
    (RefRank.along x v t) L.hasFDerivAt).fderiv) w

variable [Fintype I]

def curve : Params I →L[ℝ] Pose I :=
  LinearMap.toContinuousLinearMap
    { toFun := Function.curry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def flatten : Pose I →L[ℝ] Params I :=
  LinearMap.toContinuousLinearMap
    { toFun := Function.uncurry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable [DecidableEq I]
def cross (s : Finset I) : Params I × Params I →L[ℝ] Params I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x p => if p.1 ∈ s then x.2 p else x.1 p
      map_add' := by intros; funext p; by_cases h : p.1 ∈ s <;> simp [h]
      map_smul' := by intros; funext p; by_cases h : p.1 ∈ s <;> simp [h] }

theorem cross_diag (s : Finset I) (x : Params I) : cross s (x,x) = x := by
  funext p
  change (if p.1 ∈ s then x p else x p) = x p
  simp

theorem cross_left (s : Finset I) (i : s) (d : DOF) :
    cross s (0,basisVector i.val d) = basisVector i.val d := by
  funext p
  change (if p.1 ∈ s then _ else (0 : Params I) p) = _
  by_cases h : p.1 ∈ s
  · rw [if_pos h]
  · have hn : p ≠ (i.val,d) := by rintro rfl; exact h i.property
    rw [if_neg h,basisVector,Pi.single_eq_of_ne hn]
    rfl

theorem cross_right (s : Finset I) (j : ↥(sᶜ)) (d : DOF) :
    cross s (basisVector j.val d,0) = basisVector j.val d := by
  funext p
  change (if p.1 ∈ s then (0 : Params I) p else _) = _
  by_cases h : p.1 ∈ s
  · have hn : p ≠ (j.val,d) := by rintro rfl; exact (Finset.mem_compl.mp j.property) h
    rw [if_pos h,basisVector,Pi.single_eq_of_ne hn]
    rfl
  · rw [if_neg h]

def evaluations (s : Finset I) : (Params I →L[ℝ] ℝ) →ₗ[ℝ] (s × DOF → ℝ) where
  toFun l i := l (basisVector i.1.val i.2)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem rank_cross (A : RefRank.Cut I) (F : Params I → ℝ) (x : Params I)
    (h : ContDiffAt ℝ 2 F x) :
    (cutMatrix A F x).rank ≤ order (F ∘ cross A.val) (x,x) := by
  let M := mixed (F ∘ cross A.val) (x,x)
  let W := LinearMap.range M.toLinearMap
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ (Submodule.finrank_map_le (evaluations A.val) W)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,d⟩,rfl⟩
  refine ⟨M (basisVector j.val d),⟨_,rfl⟩,?_⟩
  funext i
  change second (F ∘ cross A.val) (x,x) (basisVector j.val d,0) (0,basisVector i.1.val i.2) =
    second F x (basisVector j.val d) (basisVector i.1.val i.2)
  rw [pull_second F _ _ (by rwa [cross_diag]),cross_diag,cross_right A.val j,cross_left A.val i.1]

end OSG.Train
