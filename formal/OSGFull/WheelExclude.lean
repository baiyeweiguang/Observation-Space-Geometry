import OSGFull.WheelCarry
import OSGFull.WheelCycle
noncomputable section
open Matrix OSG.LocalFamily OSG.Segment ObsGeom Filter Set
open scoped Topology
namespace OSG.Wheel
variable {n : ℕ}

def identifies (U : Set Model3) := ∀ s ∈ U, ∀ y ∈ U, calibrated s → calibrated y →
  output s = output y → relative s = relative y

def near (U : Set Model3) (x : World n) : Prop :=
  ∀ i b, part x i b ∈ U

theorem obstruction (x z : World n) (U : Set Model3) (hu : identifies U) (hz : near U z)
    (t : ℝ) (ht : ∀ i b, twist (part x i b) i b (turn t) ∈ U)
    (he : photos z = disturbed x t) : turn t = 1 := by
  have e (i : N n) (b : Bool) := hu _ (hz i b) _ (ht i b)
    (part_calibrated _ _ _) (twist_calibrated _ i b _ (part_calibrated _ _ _) (turn_proper t))
    (congrFun (congrFun he i) b)
  let A := fun (y : World n) (i : N n) => Matrix.of (rotations y (i,0))
  let B := fun (y : World n) (i : N n) => Matrix.of (rotations y (i,1))
  refine cycle (A x) (B x) (A z) (B z) _ (fun _ => rotV_proper _)
    (fun _ => rotV_proper _) (fun _ => rotV_proper _) (fun _ => rotV_proper _) (turn_proper t) ?_ ?_
  · intro i
    have h := e i false
    simp only [relative,twist_rot,fault,Sum.inl.injEq,one_ne_zero,
      and_false,and_true,if_false] at h
    exact h
  · intro i
    have h := e i true
    simp only [relative,twist_rot,fault,Bool.true_eq_false,false_and,and_false,if_false] at h
    exact h

theorem twist_cont (s : Model3) (i : N n) (b : Bool) :
    Continuous (fun t => twist s i b (turn t)) := by
  unfold twist
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro c
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  by_cases h : fault i b c
  · simp only [if_pos h]
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    exact ((continuous_const.mul (turn_cont 0 k)).add (continuous_const.mul (turn_cont 1 k))).add (continuous_const.mul (turn_cont 2 k))
  simp only [if_neg h]
  exact continuous_const

theorem excluded (x : World n) (U : Set Model3) (hu : identifies U) (hx : near (interior U) x)
    (V : Set (World n)) (hv : ∀ z ∈ V, near U z) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), disturbed x t ∉ photos '' V := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i b, twist (part x i b) i b (turn t) ∈ U := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    apply (twist_cont (part x i b) i b).continuousAt.eventually
    simp only [turn_zero,twist_one]
    exact mem_interior_iff_mem_nhds.mp (hx i b)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hh hn
  rintro ⟨z,hz,he⟩
  exact turn_ne t hn (obstruction x z U hu (hv z hz) t hh he)

end OSG.Wheel
