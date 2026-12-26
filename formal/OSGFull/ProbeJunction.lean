import OSGFull.ProbeEight
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

/-- For x and y directed lines from 0 and B, the first multiplier in
    the intersection equation a x − b y = B. -/
def ratio (x y B : V3) := ((B ⨯₃ y) ⬝ᵥ (x ⨯₃ y)) / ((x ⨯₃ y) ⬝ᵥ (x ⨯₃ y))

theorem ratio_eq {x y B : V3} (hne : x ⨯₃ y ≠ 0) {a b : ℝ}
    (he : a • x - b • y = B) : ratio x y B = a := by
  rw [ratio,← he,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    map_smul,LinearMap.smul_apply,cross_self,smul_zero,sub_zero,smul_dotProduct,
    smul_eq_mul,mul_div_cancel_right₀ _ (dot_nonzero3 _ hne).ne']

theorem ratio_scale {x y B : V3} (hne : x ⨯₃ y ≠ 0) {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : x - y = B) :
    ratio (a • x) (b • y) (c • B) * a = c := by
  have hn : (a • x) ⨯₃ (b • y) ≠ 0 := by
    rw [map_smul,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero hb (smul_ne_zero ha hne)
  have hx : (c*a⁻¹) • (a • x) - (c*b⁻¹) • (b • y) = c • B := by
    rw [← smul_smul,← smul_smul,inv_smul_smul₀ ha,inv_smul_smul₀ hb,← smul_sub,he]
  rw [ratio_eq hn hx,mul_assoc,inv_mul_cancel₀ ha,mul_one]

theorem unscale_cross {a b : ℝ} {x y : V3} (h : (a • x) ⨯₃ (b • y) ≠ 0) :
    x ⨯₃ y ≠ 0 := by
  intro hz
  rw [map_smul,map_smul,LinearMap.smul_apply,hz,smul_zero,smul_zero] at h
  exact h rfl

theorem reverse_cross {x y : V3} (h : x ⨯₃ y ≠ 0) : y ⨯₃ x ≠ 0 := by
  rw [← cross_anticomm,neg_ne_zero]
  exact h

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem smooth_cross {u v : X → V3} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun z => u z ⨯₃ v z) x := by
  have h := contDiffAt_pi.mp hu
  have g := contDiffAt_pi.mp hv
  refine contDiffAt_pi.mpr fun k => ?_
  fin_cases k <;> simp [cross_apply] <;>
    repeat' first | exact h _ | exact g _ | apply ContDiffAt.sub | apply ContDiffAt.mul

theorem smooth_dot {u v : X → V3} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (fun z => u z ⬝ᵥ v z) x := by
  have h := contDiffAt_pi.mp hu
  have g := contDiffAt_pi.mp hv
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

theorem smooth_ratio {u v B : X → V3} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x)
    (hB : ContDiffAt ℝ 1 B x) (hn : u x ⨯₃ v x ≠ 0) :
    ContDiffAt ℝ 1 (fun z => ratio (u z) (v z) (B z)) x :=
  (smooth_dot (smooth_cross hB hv) (smooth_cross hu hv)).div
    (smooth_dot (smooth_cross hu hv) (smooth_cross hu hv)) (dot_nonzero3 _ hn).ne'

theorem smooth_unrotate {s : X → Scene} {u : X → V3} (hs : ContDiffAt ℝ 1 s x)
    (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun z => (rotation (s z))ᵀ *ᵥ u z) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h (j) := contDiffAt_pi.mp (contDiffAt_pi.mp hs.fst j) i
  have g := contDiffAt_pi.mp hu
  simp only [mulVec,dotProduct,Fin.sum_univ_three,rotation,Matrix.transpose_apply,Matrix.of_apply]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

end OSG.Probe
