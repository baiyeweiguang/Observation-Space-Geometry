import OSGFull.MixedBoundMinimum
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


structure Representation (K : X × Y → ℝ) (a : X × Y)
    (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r)
    (S : Set X) (T : Set Y) (Z : Set (Coord r)) : Prop where
  base : z a = 0
  left : ∀ p ∈ S ×ˢ Z, ContDiffAt ℝ ∞ U p
  right : ∀ p ∈ Z ×ˢ T, ContDiffAt ℝ ∞ V p
  pos : ∀ x ∈ S, ∀ y ∈ T, ∀ w ∈ Z, Curvature U V x y w
  smooth : ∀ p ∈ S ×ˢ T, ContDiffAt ℝ ∞ z p
  opt : ∀ x ∈ S, ∀ y ∈ T, z (x,y) ∈ interior Z ∧
    K (x,y) = U (x,z (x,y)) + V (z (x,y),y)
  strong : ∀ x ∈ S, ∀ y ∈ T, ∀ w ∈ Z,
    K (x,y) + (∑ i, (w i - z (x,y) i) ^ 2) / 4 ≤ U (x,w) + V (w,y)
  unique : ∀ x ∈ S, ∀ y ∈ T, ∀ w ∈ Z,
    U (x,w) + V (w,y) ≤ K (x,y) → w = z (x,y)

theorem Representation.majorizes {K : X × Y → ℝ} {a : X × Y}
    {U : X × Coord r → ℝ} {V : Coord r × Y → ℝ} {z : X × Y → Coord r}
    {S : Set X} {T : Set Y} {Z : Set (Coord r)} (h : Representation K a U V z S T Z) :
    ∀ x ∈ S, ∀ y ∈ T, ∀ w ∈ Z, K (x,y) ≤ U (x,w) + V (w,y) := by
  intro x hx y hy w hw
  apply le_trans _ (h.strong x hx y hy w hw)
  exact le_add_of_nonneg_right (by positivity)

theorem representation (K : X × Y → ℝ) (a : X × Y)
    (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (z : X × Y → Coord r)
    (h : Stationary K a U V z) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ∀ S T, S ⊆ closedBall a.1 ρ → T ⊆ closedBall a.2 ρ →
      Representation K a U V z S T (closedBall 0 R) := by
  obtain ⟨h0,hu,hv,hz,he,hb⟩ := h
  obtain ⟨R,hr,hp⟩ := positive_patch U V a hu hv hb
  let Z := closedBall (0:Coord r) R
  have hmid : z a ∈ interior Z := by
    rw [h0,mem_interior_iff_mem_nhds]
    exact closedBall_mem_nhds _ hr
  have ht := hz.atPoint.continuousAt.eventually (isOpen_interior.eventually_mem hmid)
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (hz.and (ht.and he))
  let ρ := min R (d/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hle : ρ ≤ R := min_le_left _ _
  have hlt : ρ < d := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ρ,R,hρ,hr,?_⟩
  intro S T hS hT
  have hsx : S ⊆ closedBall a.1 R := hS.trans (closedBall_subset_closedBall hle)
  have hty : T ⊆ closedBall a.2 R := hT.trans (closedBall_subset_closedBall hle)
  have hmem (p : X × Y) (hm : p ∈ S ×ˢ T) : p ∈ ball a d := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt (mem_closedBall.mp (hS hm.1)) hlt)
      (lt_of_le_of_lt (mem_closedBall.mp (hT hm.2)) hlt)
  have hopt (x : X) (hx : x ∈ S) (y : Y) (hy : y ∈ T) := (hs (hmem (x,y) ⟨hx,hy⟩)).2
  have hmin : ∀ x ∈ S, ∀ y ∈ T, ∀ w ∈ Z,
      K (x,y) + (∑ i, (w i - z (x,y) i) ^ 2) / 4 ≤ U (x,w) + V (w,y) := by
    intro x hx y hy w hw
    obtain ⟨hzz,he',hst⟩ := hopt x hx y hy
    rw [he']
    exact minimum U V x y Z (convex_closedBall _ _) (hp x (hsx hx) y (hty hy))
      (z (x,y)) (interior_subset hzz) hst w hw
  refine ⟨h0,?_,?_,fun x hx y hy w hw => (hp x (hsx hx) y (hty hy) w hw).2.2,
    fun p hm => (hs (hmem p hm)).1,?_,hmin,?_⟩
  · exact fun p hm => (hp _ (hsx hm.1) _ (mem_closedBall_self hr.le) _ hm.2).1
  · exact fun p hm => (hp _ (mem_closedBall_self hr.le) _ (hty hm.2) _ hm.1).2.1
  · intro x hx y hy
    exact ⟨(hopt x hx y hy).1,(hopt x hx y hy).2.1⟩
  · intro x hx y hy w hw hw'
    have hle' := (hmin x hx y hy w hw).trans hw'
    have hh := sup_squared (w - z (x,y))
    simp only [Pi.sub_apply] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - z (x,y))]))

end OSG.Normal
