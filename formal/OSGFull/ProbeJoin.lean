import OSGFull.ProbeWorld
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

theorem back_world {r : Scene} (hr : Proper (rotation r)) (a c : ℝ) (x : V3) :
    back (stretch c r) (a • (rotation r *ᵥ x)) = a • x := by
  change (rotation r)ᵀ *ᵥ (a • (rotation r *ᵥ x)) = _
  rw [mulVec_smul,mulVec_mulVec,hr.1,one_mulVec]

theorem back_simple {r : Scene} (hr : Proper (rotation r)) (x : V3) :
    back r (rotation r *ᵥ x) = x := by
  unfold back
  rw [mulVec_mulVec,hr.1,one_mulVec]

theorem ray_inv {x : V3} (hx : 0 < x 2) : ray (pixel x) = (x 2)⁻¹ • x := by
  exact (inv_smul_smul₀ hx.ne' (ray (pixel x))).symm.trans
    (congrArg (fun z => (x 2)⁻¹ • z) (ray_pixel _ hx))

theorem body_join {r : Scene} (hr : Proper (rotation r)) (w : Body) (c : ℝ)
    (a : Bool → ℝ) (ha : ∀ b, a b ≠ 0)
    (hs : bodyOK (stretch c r) (fun b => stretch (a b) (side r w b))) :
    joinBody (stretch c r) (fun b => stretch (a b) (side r w b)) =
      (stretch c w.1,c • w.2) := by
  let x := w.1.2.1
  let y := x - r.2.1
  change (a false • x) ⨯₃ back (stretch c r) (a true • (rotation r *ᵥ y)) ≠ 0 at hs
  rw [back_world hr] at hs
  have hn := unscale_cross hs
  have h₁ : x - y = r.2.1 := sub_sub_cancel _ _
  have h₂ : y - x = -r.2.1 := by rw [← neg_sub,h₁]
  have hu := ratio_scale (c := c) hn (ha false) (ha true) h₁
  have hv := ratio_scale (c := c) (reverse_cross hn) (ha true) (ha false) h₂
  change (stretch (ratio (a false • x) (back (stretch c r) (a true • (rotation r *ᵥ y)))
    (c • r.2.1)) (stretch (a false) w.1),
    fun k => ratio (back (stretch c r) (a true • (rotation r *ᵥ y))) (a false • x)
      (-(c • r.2.1)) • back (stretch c r) (a true • (rotation r *ᵥ (w.2 k-r.2.1))) + c • r.2.1) = _
  simp only [back_world hr,← smul_neg]
  refine Prod.ext ?_ ?_
  · simp only [stretch,smul_smul,hu]
  · funext k
    simp only [Pi.smul_apply,smul_smul,hv,← smul_add,sub_add_cancel]

theorem land_join {r : Scene} (hr : Proper (rotation r)) (x : V3) (hx : inFront r x)
    (c : ℝ) (hs : landOK (stretch c r) (landmark r x)) :
    joinLand (stretch c r) (landmark r x) = c • x := by
  let y := rotation r *ᵥ (x-r.2.1)
  have ha := ray_inv hx.1
  have hb : back (stretch c r) (ray (pixel y)) = (y 2)⁻¹ • (x-r.2.1) := by
    rw [ray_inv hx.2]
    exact back_world hr _ _ _
  change ray (pixel x) ⨯₃ back (stretch c r) (ray (pixel y)) ≠ 0 at hs
  rw [ha,hb] at hs
  have h := ratio_scale (c := c) (unscale_cross hs) (inv_ne_zero hx.1.ne')
    (inv_ne_zero hx.2.ne') (sub_sub_cancel x r.2.1)
  change ratio (ray (pixel x)) (back (stretch c r) (ray (pixel y))) (c • r.2.1) •
    ray (pixel x) = _
  rw [ha,hb,smul_smul,h]

variable {C P : Type}

theorem target_separated {s : World C P} (hs : Test s) : Separated (parts s) := by
  have hr := hs.refs.physical.1
  constructor
  · intro i
    change (s.2.1 i).1.2.1 ⨯₃ back s.1 (rotation s.1 *ᵥ ((s.2.1 i).1.2.1-s.1.2.1)) ≠ 0
    rw [back_simple hr]
    exact hs.centers_off i
  · intro j
    let x := s.2.2 j
    let y := rotation s.1 *ᵥ (x-s.1.2.1)
    have hx := hs.points j
    change ray (pixel x) ⨯₃ back s.1 (ray (pixel y)) ≠ 0
    have hb : back s.1 (ray (pixel y)) = (y 2)⁻¹ • (x-s.1.2.1) := by
      rw [ray_inv hx.2]
      unfold back
      rw [mulVec_smul]
      exact congrArg (fun z => (y 2)⁻¹ • z) (back_simple hr _)
    rw [ray_inv hx.1,hb,map_smul,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero (inv_ne_zero hx.2.ne')
      (smul_ne_zero (inv_ne_zero hx.1.ne') (hs.points_off j))

end OSG.Probe
