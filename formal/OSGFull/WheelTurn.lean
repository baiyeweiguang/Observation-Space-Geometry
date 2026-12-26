import OSGFull.WheelGraph
import OSGFull.WheelRetraction
open Matrix ObsGeom Filter Topology
noncomputable section
namespace OSG.Wheel

def turn (t : ℝ) : M3 := Matrix.of (rotV ![t,0,0])

theorem turn_proper (t : ℝ) : Proper (turn t) := rotV_proper _

theorem turn_zero : turn 0 = 1 := by
  have h : (![0,0,0] : V3) = 0 := by funext i;fin_cases i <;> rfl
  rw [turn,h,rotV_zero]
  rfl

theorem turn_ne (t : ℝ) (h : t ≠ 0) : turn t ≠ 1 := by
  intro e
  have he : rotV ![t,0,0] = rotV 0 := by
    rw [rotV_zero]
    exact congrArg (fun R : M3 => fun i j => R i j) e
  have hn := congrArg backV he
  rw [backV_rotV,backV_rotV] at hn
  exact h (congrFun hn 0)

theorem turn_cont (i j : Fin 3) : Continuous (fun t => turn t i j) := by
  have h : Continuous (fun t : ℝ => (![t,0,0] : V3)) := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop
  exact continuous_apply j |>.comp ((continuous_apply i).comp (rotV_contDiff.continuous.comp h))

def follow (v : V3) (t : ℝ) : V3 :=
  backV (fun i j => (Matrix.of (rotV v)*turn t) i j)

theorem follow_zero (v : V3) : follow v 0 = v := by
  simp only [follow,turn_zero,Matrix.mul_one,Matrix.of_apply]
  exact backV_rotV v

theorem follow_near : ∀ᶠ v in 𝓝 (0:V3), ContinuousAt (follow v) 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), Matrix.of (rotV (follow v t)) = Matrix.of (rotV v)*turn t := by
  have hv : Tendsto rotV (𝓝 0) (𝓝 (fun i j => (1:M3) i j)) := by
    rw [← rotV_zero]
    exact rotV_smooth.continuousAt
  filter_upwards [hv.eventually (backV_smooth.eventually (by norm_num)),
    hv.eventually rotV_right.eventually_nhds] with v hc he
  let f := fun t i j => (Matrix.of (rotV v)*turn t) i j
  have h : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [f,Matrix.mul_apply,Fin.sum_univ_three]
    exact ((continuous_const.mul (turn_cont 0 j)).add (continuous_const.mul (turn_cont 1 j))).add
      (continuous_const.mul (turn_cont 2 j))
  have h₀ : f 0 = rotV v := by simp [f,turn_zero]
  have ht : Tendsto f (𝓝 0) (𝓝 (rotV v)) := by
    rw [← h₀]
    exact h.continuousAt
  have hh : ContinuousAt backV (f 0) := by rw [h₀];exact hc.continuousAt
  refine ⟨hh.comp h.continuousAt,?_⟩
  filter_upwards [ht.eventually he] with t e
  have hp : Proper (Matrix.of (f t)) := by
    let R := Matrix.of (rotV v)
    change Proper (R*turn t)
    have hr : Proper R := rotV_proper _
    constructor
    · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,hr.1,Matrix.one_mul,
        (turn_proper t).1]
    · rw [Matrix.det_mul,hr.2,(turn_proper t).2,one_mul]
  exact congrArg Matrix.of (e hp)

end OSG.Wheel
