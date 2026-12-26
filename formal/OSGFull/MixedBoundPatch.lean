import OSGFull.MixedBoundDirections
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

theorem variation (B : X × Y →L[ℝ] X × Y →L[ℝ] ℝ)
    (P : Coord r →L[ℝ] X) (Q : Coord r →L[ℝ] Y) (u : Coord r) :
    B (P u,0) (0,Q u) ≤ ‖B‖ * ‖P‖ * ‖Q‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖B (P u,0) (0,Q u)‖ := le_abs_self _
    _ ≤ ‖B (P u,0)‖ * ‖((0,Q u) : X × Y)‖ := (B _).le_opNorm _
    _ ≤ ‖B‖ * ‖((P u,0) : X × Y)‖ * ‖((0,Q u) : X × Y)‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ * ‖P u‖ * ‖Q u‖ := by simp [Prod.norm_def]
    _ ≤ ‖B‖ * (‖P‖ * ‖u‖) * (‖Q‖ * ‖u‖) := by
      gcongr
      · exact P.le_opNorm _
      · exact Q.le_opNorm _
    _ = _ := by ring

theorem small_variation {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    (D : A → E) (a : A) (hd : ContinuousAt D a) (p q : ℝ) :
    ∀ᶠ b in 𝓝 a, ‖D b - D a‖ * p * q < 1/2 := by
  have hc : ContinuousAt (fun b => ‖D b - D a‖ * p * q) a :=
    ((hd.sub continuousAt_const).norm.mul continuousAt_const).mul continuousAt_const
  exact hc.eventually (gt_mem_nhds (by simp))

theorem near_negative (K : X × Y → ℝ) (a : X × Y) (h : ContDiffAt ℝ 2 K a)
    (P : Coord r →L[ℝ] X) (Q : Coord r →L[ℝ] Y)
    (hm : ∀ u, mixed K a (P u) (Q u) ≤ -(‖u‖ ^ 2)) :
    ∀ᶠ b in 𝓝 a, ContDiffAt ℝ 2 K b ∧
      ∀ u, mixed K b (P u) (Q u) ≤ -(‖u‖ ^ 2) / 2 := by
  let D := fderiv ℝ (fderiv ℝ K)
  have hd : ContinuousAt D a :=
    (h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
  have he := small_variation D a hd ‖P‖ ‖Q‖
  filter_upwards [h.eventually (by norm_num),he] with b hb hlt
  refine ⟨hb,fun u => ?_⟩
  have hh := (variation (D b - D a) P Q u).trans
    (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _))
  change mixed K b (P u) (Q u) - mixed K a (P u) (Q u) ≤ _ at hh
  linarith [hm u]

theorem patch [FiniteDimensional ℝ Y] (K : X × Y → ℝ) (x : X) (y : Y)
    (h : ContDiffAt ℝ 2 K (x,y)) (hr : r ≤ order K (x,y))
    (S : Set X) (T : Set Y) (hs : S ∈ 𝓝 x) (ht : T ∈ 𝓝 y) :
    ∃ (P : Coord r →L[ℝ] X) (Q : Coord r →L[ℝ] Y) (δ : ℝ), 0 < δ ∧
      ∀ u ∈ Metric.closedBall (0 : Coord r) δ, ∀ v ∈ Metric.closedBall (0 : Coord r) δ,
        (x + P u ∈ S ∧ y + Q v ∈ T) ∧ ContDiffAt ℝ 2 K (x + P u,y + Q v) ∧
        ∀ d, mixed K (x + P u,y + Q v) (P d) (Q d) ≤ -(‖d‖ ^ 2) / 2 := by
  obtain ⟨P,Q,hpq⟩ := directions (mixed K (x,y)) hr
  let f : Coord r × Coord r → X × Y := fun z => (x + P z.1,y + Q z.2)
  have hc : Tendsto f (𝓝 0) (𝓝 (x,y)) := by
    have hfc : Continuous f := by unfold f; fun_prop
    simpa [f] using (hfc.tendsto (0 : Coord r × Coord r))
  have hp := hc.eventually ((show ∀ᶠ b in 𝓝 (x,y), b ∈ S ×ˢ T from
    prod_mem_nhds hs ht).and (near_negative K (x,y) h P Q hpq))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.1 hp
  refine ⟨P,Q,δ/2,by positivity,?_⟩
  intro u hu v hv
  have hm : (u,v) ∈ Metric.ball (0 : Coord r × Coord r) δ := by
    simp only [Metric.mem_closedBall,dist_zero_right] at hu hv
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (by dsimp; linarith) (by dsimp; linarith)
  exact hsub hm

end OSG.MixedBound
