import OSGFull.MixedBoundStationary
import OSGFull.MixedBoundPatch
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


def Curvature (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (x : X) (y : Y)
    (w : Coord r) : Prop :=
  ∀ d : Coord r, (∑ i, d i ^ 2) / 2 ≤ fderiv ℝ (fderiv ℝ U) (x,w) (0,d) (0,d) +
    fderiv ℝ (fderiv ℝ V) (w,y) (d,0) (d,0)

theorem uniform_hessian (F : X → ℝ) (a : X) (h : Smooth F a) :
    ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ F b ∧ ∀ d,
      fderiv ℝ (fderiv ℝ F) a d d - ‖d‖ ^ 2 / 4 ≤ fderiv ℝ (fderiv ℝ F) b d d := by
  let D := fderiv ℝ (fderiv ℝ F)
  have hd : ContinuousAt D a := h.grad.grad.atPoint.continuousAt
  have he := small_variation D a hd 2 1
  filter_upwards [h,he] with b hb hh
  refine ⟨hb,?_⟩
  intro d
  have hn : ‖D a - D b‖ ≤ 1 / 4 := by
    rw [norm_sub_rev (D a) (D b)]
    linarith
  let B := D a - D b
  have hm : B d d ≤ ‖d‖ ^ 2 / 4 := by
    calc
      _ ≤ ‖B d d‖ := le_abs_self _
      _ ≤ ‖B d‖ * ‖d‖ := (B d).le_opNorm _
      _ ≤ ‖B‖ * ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ ≤ 1 / 4 * ‖d‖ * ‖d‖ := by gcongr
      _ = _ := by ring
  change D a d d - D b d d ≤ _ at hm
  exact sub_le_comm.mp hm

theorem positive_patch (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (a : X × Y)
    (hu : Smooth U (a.1,0)) (hv : Smooth V (0,a.2))
    (he : ∀ h k, fderiv ℝ (fderiv ℝ U) (a.1,0) (0,h) (0,k) +
      fderiv ℝ (fderiv ℝ V) (0,a.2) (h,0) (k,0) = ∑ i, h i * k i) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ closedBall a.1 R, ∀ y ∈ closedBall a.2 R,
      ∀ w ∈ closedBall (0 : Coord r) R, ContDiffAt ℝ ∞ U (x,w) ∧
      ContDiffAt ℝ ∞ V (w,y) ∧ Curvature U V x y w := by
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (uniform_hessian U (a.1,0) hu)
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp (uniform_hessian V (0,a.2) hv)
  let R := min s t / 2
  have hR : 0 < R := by unfold R; positivity
  have hRs : R < s := by unfold R; linarith [min_le_left s t,lt_min hs ht]
  have hRt : R < t := by unfold R; linarith [min_le_right s t,lt_min hs ht]
  refine ⟨R,hR,?_⟩
  intro x hx y hy w hw
  rw [Metric.mem_closedBall] at hx hy hw
  have hsx : (x,w) ∈ ball (a.1,(0:Coord r)) s := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt hx hRs) (lt_of_le_of_lt hw hRs)
  have hty : (w,y) ∈ ball ((0:Coord r),a.2) t := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt hw hRt) (lt_of_le_of_lt hy hRt)
  obtain ⟨h₁,h₂⟩ := hs' hsx
  obtain ⟨h₃,h₄⟩ := ht' hty
  refine ⟨h₁,h₃,?_⟩
  intro d
  have hleft := h₂ (0,d)
  have hright := h₄ (d,0)
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    max_eq_left (norm_nonneg _)] at hleft hright
  have hh := he d d
  simp only [← sq] at hh
  linarith [sup_squared d]

end OSG.Normal
