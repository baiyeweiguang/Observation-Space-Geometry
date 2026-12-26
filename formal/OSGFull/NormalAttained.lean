import OSGFull.NormalImplicit
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem inside [FiniteDimensional ℝ Y] (F : Y → ℝ) (S V : Set Y) (y : Y) (r δ : ℝ)
    (hr : 0 < r) (hc : ContinuousOn F (Metric.closedBall y r))
    (hm : ∀ z, z ∈ Metric.closedBall y r → z ∈ S ∧ z ∈ V)
    (hy : F y < δ) (hl : ∀ z, z ∈ S → F z < δ → z ∈ Metric.ball y r) :
    ∃ z ∈ V, z ∈ S ∧ IsLocalMin F z ∧ sInf (F '' S) = F z := by
  have hy' : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  obtain ⟨z,hz,h⟩ := (isCompact_closedBall y r).exists_isMinOn ⟨y,hy'⟩ hc
  have hd : F z < δ := lt_of_le_of_lt (h hy') hy
  have hv := (hm z hz).1
  have hb := hl z hv hd
  have hmin : IsMinOn F S z := by
    intro x hx
    rcases lt_or_ge (F x) δ with h'|h'
    · exact h (Metric.ball_subset_closedBall (hl x hx h'))
    · exact hd.le.trans h'
  have hi : IsLeast (F '' S) (F z) := by
    refine ⟨⟨z,hv,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmin hx
  exact ⟨z,(hm z hz).2,hv,h.isLocalMin
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hb) Metric.ball_subset_closedBall),hi.csInf_eq⟩

omit [NormedSpace ℝ X] in
theorem localized [FiniteDimensional ℝ Y] (F : X → Y → ℝ) (S : X → Y → Prop) (x : X) (y : Y)
    (hS : ∀ᶠ p : X × Y in 𝓝 (x,y), S p.1 p.2)
    (hc : ∀ u v, S u v → ContinuousAt (F u) v)
    (ht : Tendsto (fun b => F b y) (𝓝 x) (𝓝 0))
    (hL : ∀ W ∈ 𝓝 y, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 x, ∀ v, S b v → F b v < δ → v ∈ W)
    {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∀ᶠ b in 𝓝 x, ∃ z ∈ V, S b z ∧ IsLocalMin (F b) z ∧ sInf (F b '' {v | S b v}) = F b z := by
  obtain ⟨U,hU,W,hW,htrue⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW hV)
  obtain ⟨δ,hδ,hl⟩ := hL _ (Metric.ball_mem_nhds y hr)
  filter_upwards [hl,hU,ht.eventually (gt_mem_nhds hδ)] with b hb hu hδ'
  have hval : ∀ v ∈ Metric.closedBall y r, S b v := fun v hv =>
    htrue (show (b,v) ∈ U ×ˢ W from ⟨hu,(hsub hv).1⟩)
  exact inside (F b) {v | S b v} V y r δ hr
    (fun v hv => (hc b v (hval v hv)).continuousWithinAt)
    (fun v hv => ⟨hval v hv,(hsub hv).2⟩) hδ' hb

end OSG.Normal
