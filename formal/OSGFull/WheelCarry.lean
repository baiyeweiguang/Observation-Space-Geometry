import OSGFull.WheelTwist
import OSGFull.WheelScene
import OSGFull.WheelTurn
open Matrix OSG.LocalFamily ObsGeom Filter Set
open scoped Topology
noncomputable section
namespace OSG.Wheel
variable {n : ℕ}

def disturbed (x : World n) (t : ℝ) : Data n :=
  fun i b => output (twist (part x i b) i b (turn t))

def lift (x : World n) (g : N n) (t : ℝ) : World n :=
  (fun c => if after g c then follow (x.1 c) t else x.1 c, x.2.1,
    fun i b j => if g < i then (turn t)ᵀ *ᵥ x.2.2 i b j else x.2.2 i b j)

def ready (x : World n) := ∀ c, ContinuousAt (follow (x.1 c)) 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), Matrix.of (rotV (follow (x.1 c) t)) = Matrix.of (rotV (x.1 c))*turn t

theorem ready_near (n : ℕ) : ∀ᶠ x in 𝓝 (initial n), ready x := by
  apply eventually_all.mpr
  intro c
  have h := continuousAt_pi.mp
    (show ContinuousAt (fun x : World n => x.1) (initial n) from continuousAt_fst) c
  exact h.eventually follow_near

theorem lift_zero (x : World n) (g : N n) : lift x g 0 = x := by
  simp [lift,follow_zero,turn_zero]

theorem lift_cont (x : World n) (hr : ready x) (g : N n) :
    ContinuousAt (lift x g) 0 := by
  unfold lift
  apply ContinuousAt.prodMk
  · refine continuousAt_pi.mpr fun c => ?_
    by_cases h : after g c
    · simpa only [if_pos h] using (hr c).1
    simp only [if_neg h]
    exact continuousAt_const
  apply ContinuousAt.prodMk continuousAt_const
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun b => continuousAt_pi.mpr fun j => ?_
  by_cases h : g < i
  · simp only [if_pos h]
    have ht : Continuous turn := continuous_matrix fun i j => turn_cont i j
    exact (ht.matrix_transpose.matrix_mulVec continuous_const).continuousAt
  simp only [if_neg h]
  exact continuousAt_const

theorem lift_agrees (x : World n) (hr : ready x) (g : N n) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, i ≠ g → photos (lift x g t) i = disturbed x t i := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ c, Matrix.of (rotV (follow (x.1 c) t)) =
      Matrix.of (rotV (x.1 c))*turn t := eventually_all.mpr fun c => (hr c).2
  filter_upwards [h] with t ht i hi
  funext b
  unfold photos disturbed
  refine preserved g i hi b (part x i b) (part (lift x g t) i b) (turn t) (turn_proper t) ?_ ?_ ?_
  case refine_2 => funext c; simp only [T,part,block,lift]
  case refine_3 => intro j; simp only [P,part,block,lift]
  simp only [R,part,block,lift,rotations,Function.comp_apply]
  intro c
  let d := sensor i b c
  change Matrix.of (rotV (if after g d then follow (x.1 d) t else x.1 d)) =
    if after g d then Matrix.of (rotV (x.1 d)) * turn t else Matrix.of (rotV (x.1 d))
  by_cases hk : after g d
  · rw [if_pos hk,if_pos hk]
    exact ht d
  rw [if_neg hk,if_neg hk]

theorem fill (x : World n) (hr : ready x) (hc : ContinuousAt photos x)
    (U : Set (World n)) (hu : U ∈ 𝓝 x) (V : Set (Data n)) (hv : V ∈ 𝓝 (photos x)) (g : N n) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ z ∈ U, photos z ∈ V ∧ ∀ i, i ≠ g → photos z i = disturbed x t i := by
  have ht : Tendsto (lift x g) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,lift_zero] using lift_cont x hr g
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht hu,(hc.tendsto.comp ht) hv,lift_agrees x hr g] with t ha hb he
  exact ⟨lift x g t,ha,hb,he⟩

theorem limit (x : World n) (hr : ready x) (hc : ContinuousAt photos x) (hn : 0 < n) :
    Tendsto (disturbed x) (𝓝[≠] 0) (𝓝 (photos x)) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨g,hg⟩ : ∃ g : N n, i ≠ g := by
    by_cases h : i = 0
    · exact ⟨Fin.last n,by rw [h]; intro e; have := congrArg Fin.val e; simp at this;omega⟩
    exact ⟨0,h⟩
  have ht : Tendsto (lift x g) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,lift_zero] using lift_cont x hr g
  apply (tendsto_pi_nhds.mp (hc.tendsto.comp ht) i).congr'
  filter_upwards [lift_agrees x hr g] with t h
  exact h i hg

end OSG.Wheel
