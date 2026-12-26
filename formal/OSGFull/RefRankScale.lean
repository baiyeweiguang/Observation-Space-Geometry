import OSGFull.RefRankBase
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

def colScale (r : ℝ) (j : DOF) := if j.1 = 0 then r else 1

theorem scale_num (q : V3) (r : ℝ) (i : Fin 2) (j : Axis) :
    numerator (r • q) i j = r * numerator q i j := by
  fin_cases i <;> fin_cases j <;> simp [numerator]

theorem scale_turn (q : V3) (r : ℝ) (i j : Axis) :
    turn (r • q) i j = r * turn q i j := by
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem scale_motion (q : V3) (r : ℝ) (i : Axis) (j : DOF) :
    motion (r • q) i j * colScale r j = r * motion q i j := by
  by_cases h : j.1 = 0
  · simp [motion,colScale,h,mul_comm]
  · simp [motion,colScale,h,scale_turn]

theorem scale_clear (q : V3) (r : ℝ) (i : Axis) (j : DOF) :
    clearEntry (r • q) i j * colScale r j = r^3 * clearEntry q i j := by
  simp only [clearEntry,add_mul,mul_assoc,scale_motion,scale_num]
  ring

theorem scale_feature (q : V3) {r : ℝ} (hr : r ≠ 0) (i : Axis) (j : DOF) :
    r * (feature 1 (r • q) i j * colScale r j) = feature 1 q i j := by
  rw [clear_feature,clear_feature,mul_assoc,scale_clear,Pi.smul_apply,smul_eq_mul,
    mul_pow,_root_.mul_inv_rev]
  calc
    _ = (r^4 * (r^4)⁻¹) * (((q 2)^4)⁻¹ * clearEntry q i j) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 4 hr),one_mul]

theorem analytic_num (i : Fin 2) (j : Axis) :
    ContDiff ℝ ω (fun q : V3 => numerator q i j) := by
  fin_cases i <;> fin_cases j <;> simp [numerator] <;> fun_prop

theorem analytic_motion (i : Axis) (j : DOF) :
    ContDiff ℝ ω (fun q : V3 => motion q i j) := by
  by_cases h : j.1 = 0
  · simp [motion,h]; exact contDiff_const
  · rcases j with ⟨j,k⟩
    change j ≠ 0 at h
    fin_cases i <;> fin_cases k <;> simp [motion,h,turn] <;> fun_prop

theorem analytic_clear (i : Axis) (j : DOF) :
    ContDiff ℝ ω (fun q : V3 => clearEntry q i j) := by
  simp only [clearEntry]
  repeat' first | exact analytic_num _ _ | exact analytic_motion _ _ |
    apply ContDiff.add | apply ContDiff.mul

theorem analytic_feature {q : V3} (h : q 2 ≠ 0) (i : Axis) (j : DOF) :
    ContDiffAt ℝ ω (fun x => feature 1 x i j) q := by
  simp only [clear_feature]
  exact ((show ContDiffAt ℝ ω (fun x : V3 => (x 2)^4) q by fun_prop).inv
    (pow_ne_zero 4 h)).mul (analytic_clear i j).contDiffAt

theorem analytic_scaled {q : ℝ → V3} (h : ContDiffAt ℝ ω q 0) (hn : q 0 2 ≠ 0)
    (i : Axis) (j : DOF) :
    ContDiffAt ℝ ω (fun r : ℝ => r * (feature 1 (q r) i j * colScale r j)) 0 := by
  have hc : ContDiffAt ℝ ω (fun r => colScale r j) 0 := by
    by_cases he : j.1 = 0 <;> simp [colScale,he] <;> fun_prop
  exact contDiffAt_id.mul (((analytic_feature hn i j).comp 0 h).mul hc)

end OSG.RefRank
