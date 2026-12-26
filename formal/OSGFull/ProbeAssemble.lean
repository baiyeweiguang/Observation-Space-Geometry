import OSGFull.ProbeJoin
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
set_option maxHeartbeats 300000

variable {C P : Type} [Fintype C] [Fintype P]

def centerCross (q : Parts C P) (i : C) :=
  (q.2.1 i false).2.1 ⨯₃ back q.1 (q.2.1 i true).2.1
def pointCross (q : Parts C P) (j : P) :=
  ray (q.2.2 j false) ⨯₃ back q.1 (ray (q.2.2 j true))

theorem separated_near {q : Parts C P} (hq : Separated q) : ∀ᶠ z in 𝓝 q, Separated z := by
  have h (i : C) : ContDiffAt ℝ 1 (fun z => centerCross z i) q :=
    smooth_cross (u := fun z : Parts C P => (z.2.1 i false).2.1) (by fun_prop)
      (smooth_unrotate (x := q) (s := Prod.fst) (u := fun z : Parts C P => (z.2.1 i true).2.1)
        (by fun_prop) (by fun_prop))
  have g (j : P) (b : Bool) : ContDiffAt ℝ 1 (fun z => ray (z.2.2 j b)) q :=
    ray_smooth.contDiffAt.comp (f := fun z : Parts C P => z.2.2 j b) q (by fun_prop)
  have k (j : P) : ContDiffAt ℝ 1 (fun z => pointCross z j) q :=
    smooth_cross (g j false) (smooth_unrotate (x := q) (s := Prod.fst) (by fun_prop) (g j true))
  have hc : ∀ᶠ z in 𝓝 q, ∀ i, centerCross z i ≠ 0 :=
    eventually_all.mpr fun i => (h i).continuousAt.eventually_ne (hq.bodies i)
  have hp : ∀ᶠ z in 𝓝 q, ∀ j, pointCross z j ≠ 0 :=
    eventually_all.mpr fun j => (k j).continuousAt.eventually_ne (hq.lands j)
  filter_upwards [hc,hp] with z hz gz
  exact ⟨hz,gz⟩

theorem joinBody_smooth {q : Parts C P} (hq : Separated q) (i : C) :
    ContDiffAt ℝ 1 (fun z => joinBody z.1 (z.2.1 i)) q := by
  let x (z : Parts C P) := (z.2.1 i false).2.1
  let y (z : Parts C P) := back z.1 (z.2.1 i true).2.1
  let B (z : Parts C P) := z.1.2.1
  have hx : ContDiffAt ℝ 1 x q := by unfold x; fun_prop
  have hy : ContDiffAt ℝ 1 y q :=
    smooth_unrotate (x := q) (s := Prod.fst) (u := fun z : Parts C P => (z.2.1 i true).2.1) (by fun_prop) (by fun_prop)
  have hb : ContDiffAt ℝ 1 B q := by unfold B; fun_prop
  have ha := smooth_ratio hx hy hb (hq.bodies i)
  have hc := smooth_ratio hy hx hb.neg (reverse_cross (hq.bodies i))
  apply ContDiffAt.prodMk
  · apply ContDiffAt.prodMk
    · change ContDiffAt ℝ 1 (fun z : Parts C P => (z.2.1 i false).1) q
      fun_prop
    · exact ha.smul (show ContDiffAt ℝ 1 (fun z : Parts C P => (z.2.1 i false).2) q by fun_prop)
  · refine contDiffAt_pi.mpr fun k => ?_
    exact (hc.smul (smooth_unrotate (x := q) (s := Prod.fst)
      (u := fun z : Parts C P => (z.2.1 i true).2.2 k) (by fun_prop) (by fun_prop))).add hb

theorem triangulate_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {u v B : X → V3} (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x)
    (hB : ContDiffAt ℝ 1 B x) (hn : u x ⨯₃ v x ≠ 0) :
    ContDiffAt ℝ 1 (fun z => ratio (u z) (v z) (B z) • u z) x :=
  (smooth_ratio hu hv hB hn).smul hu

theorem joinLand_smooth {q : Parts C P} (hq : Separated q) (j : P) :
    ContDiffAt ℝ 1 (fun z => joinLand z.1 (z.2.2 j)) q := by
  let x (z : Parts C P) := ray (z.2.2 j false)
  let y (z : Parts C P) := back z.1 (ray (z.2.2 j true))
  let B (z : Parts C P) := z.1.2.1
  have hx : ContDiffAt ℝ 1 x q :=
    ray_smooth.contDiffAt.comp (f := fun z : Parts C P => z.2.2 j false) q (by fun_prop)
  have hy : ContDiffAt ℝ 1 y q :=
    smooth_unrotate (x := q) (s := Prod.fst) (u := fun z => ray (z.2.2 j true))
      (by fun_prop) (ray_smooth.contDiffAt.comp (f := fun z : Parts C P => z.2.2 j true) q
        (by fun_prop))
  have hb : ContDiffAt ℝ 1 B q := by unfold B; fun_prop
  have hn : x q ⨯₃ y q ≠ 0 := hq.lands j
  change ContDiffAt ℝ 1 (fun z => ratio (x z) (y z) (B z) • x z) q
  exact triangulate_smooth hx hy hb hn

theorem assemble_smooth {q : Parts C P} (hq : Separated q) :
    ContDiffAt ℝ 1 assemble q :=
  ContDiffAt.prodMk (show ContDiffAt ℝ 1 Prod.fst q by fun_prop)
    ((contDiffAt_pi.mpr (joinBody_smooth hq)).prodMk (contDiffAt_pi.mpr (joinLand_smooth hq)))

end OSG.Probe
