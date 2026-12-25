import ObsGeom.SpectrumError
/-! A distance in the joint position and slope coordinate controls the
    single-branch error without differentiability of the envelope. -/
noncomputable section
namespace ObsGeom
open Finset
variable {I : Type*} [Fintype I]

theorem sp_scalar (x y p q : ℝ) :
    4*((p-q)*(x-y)) + ((x-y)-(p-q))^2 = ((x+p)-(y+q))^2 := by ring

theorem sp_graph (x y p q : I → ℝ) :
    4 * (saEval p (x-y) - saEval q (x-y)) ≤
      ∑ i, ((x i+p i)-(y i+q i))^2 := by
  unfold saEval
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  linarith [sp_scalar (x i) (y i) (p i) (q i),
    sq_nonneg ((x i-y i)-(p i-q i))]

theorem sp_keep (x y p q : I → ℝ) (a b branch eps : ℝ)
    (hp : b ≥ a - saEval p (x-y))
    (hq : branch ≤ -b - saEval q (x-y))
    (hr : (∑ i, ((x i+p i)-(y i+q i))^2) ≤ 4*eps) :
    branch ≤ -a + eps := by
  linarith [sp_graph x y p q]

theorem sp_box (x y p q : I → ℝ) (h : ℝ)
    (hw : ∀ i, |(x i+p i)-(y i+q i)| ≤ h) :
    (∑ i, ((x i+p i)-(y i+q i))^2) ≤ (Fintype.card I:ℝ)*h^2 := by
  have hh : (∑ i, ((x i+p i)-(y i+q i))^2) ≤ ∑ _i : I, h^2 := by
    apply sum_le_sum
    intro i _
    exact sq_le_sq' (abs_le.mp (hw i)).1 (abs_le.mp (hw i)).2
  simpa using hh

theorem sp_ratio {a b q q0 eps : ℝ} (hq0 : 0 < q0) (hq : q0 ≤ q)
    (he : 0 ≤ eps) (ha : a ≤ b) (hb : b ≤ a + q0*eps) :
    a/q ≤ b/q ∧ b/q ≤ a/q + eps := by
  have hp := hq0.trans_le hq
  refine ⟨div_le_div_of_nonneg_right ha hp.le,?_⟩
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hq he]

end ObsGeom
