import OSGFull.SlotPeak
import OSGFull.RefRankPieces
import OSGFull.RefRankEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Matrix Set Filter OSG.Flow OSG.Train OSG.RefRank
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot

variable {I : Type} [Fintype I]

def nest : Params I →L[ℝ] Pose I :=
  LinearMap.toContinuousLinearMap ⟨⟨Function.curry,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def flat (F : Pose I → ℝ) : Params I → ℝ := F ∘ nest

theorem packed (x : Params I) : pack (nest x)=x := rfl
theorem nested (x : Pose I) : nest (pack x)=x := rfl

theorem flat_two {F : Pose I → ℝ} {x : Params I} (h : ContDiffAt ℝ 2 F (nest x)) :
    ContDiffAt ℝ 2 (flat F) x := h.comp x (nest (I := I)).contDiff.contDiffAt

theorem flat_second {F : Pose I → ℝ} {x : Params I} (h : ContDiffAt ℝ 2 F (nest x))
    (v w : Params I) : second (flat F) x v w = second F (nest x) (nest v) (nest w) := by
  apply (second_rate (flat_two h) v w).unique
  apply (second_rate h (nest v) (nest w)).congr_of_eventuallyEq
  have ht := (along_rate (nest x) (nest v)).continuousAt.tendsto
  rw [along_zero] at ht
  filter_upwards [ht.eventually (h.eventually (by norm_num))] with t hh
  have e : along (nest x) (nest v) t = nest (along x v t) := by simp [along]
  rw [e] at hh ⊢
  exact DFunLike.congr_fun (((hh.differentiableAt (by norm_num)).hasFDerivAt.comp
    (f := nest) (along x v t) (nest (I := I)).hasFDerivAt).fderiv) w

theorem positive_flat {U : Set (Pose I)} {F : Pose I → ℝ} (h : Positive F U) :
    Positive (flat F) (pack '' U) := by
  rintro _ ⟨x,hx,rfl⟩
  have hc : ContDiffAt ℝ 2 F (nest (pack x)) := (h x hx).1
  refine ⟨flat_two hc,fun v hv => ?_⟩
  rw [flat_second hc]
  exact (h x hx).2 (nest v) (fun he => hv (congrArg pack he))

variable {n : Type} [Fintype n] [DecidableEq n]

theorem row_diff {F : X n → ℝ} {x : X n} (h : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (Flow.row F) x := by
  apply differentiableAt_pi.mpr
  intro i
  exact ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
    (differentiableAt_const _)

theorem j_second {F : X n → ℝ} {x : X n} (h : ContDiffAt ℝ 2 F x) (i j : n) :
    J (Flow.row F) x i j = second F x (Pi.single j 1) (Pi.single i 1) := by
  have he := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hd := he.clm_apply (hasFDerivAt_const (Pi.single i (1:ℝ)) x (𝕜 := ℝ))
  change fderiv ℝ (fun y => fderiv ℝ F y (Pi.single i 1)) x (Pi.single j 1) = _
  rw [hd.fderiv]
  simp [second]

theorem j_pos {F : X n → ℝ} {x : X n} (h : ContDiffAt ℝ 2 F x)
    (hp : ∀ v : X n, v ≠ 0 → 0 < second F x v v) :
    (J (Flow.row F) x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  have hsy := h.isSymmSndFDerivAt (by simp)
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial,j_second h,j_second h]
    exact hsy _ _
  intro v hv
  rw [star_trivial,applied_J _ _ _ (row_diff h),dotProduct_comm]
  have he := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have eq : (fun y => Leg.pair (Flow.row F y) v) = fun y => fderiv ℝ F y v :=
    funext fun y => row_dot F y v
  have hl := (Leg.pair.hasFDerivAt.comp x (row_diff h).hasFDerivAt).clm_apply
    (hasFDerivAt_const v x (𝕜 := ℝ))
  have hr := he.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
  have ha := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall
    (fun y => congrFun eq y)))) v
  change (Flow.row F x ⬝ᵥ 0) + (fderiv ℝ (Flow.row F) x v ⬝ᵥ v) =
    fderiv ℝ F x 0 + second F x v v at ha
  rw [dotProduct_zero,map_zero,zero_add,zero_add] at ha
  rw [ha]
  exact hp v hv

end OSG.Slot
