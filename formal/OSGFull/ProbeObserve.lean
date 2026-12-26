import OSGFull.ProbeWorld
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {C P : Type} [Fintype C] [Fintype P]

theorem side_contDiff (i : C) (b : Bool) :
    ContDiff ℝ 1 (fun s : World C P => (parts s).2.1 i b) := by
  cases b
  · change ContDiff ℝ 1 (fun s : World C P => (s.2.1 i).1)
    fun_prop
  · change ContDiff ℝ 1 (fun s : World C P => partner s.1 (s.2.1 i))
    unfold partner
    apply ContDiff.prodMk
    · refine contDiff_pi.mpr fun k => contDiff_pi.mpr fun l => ?_
      simp [rotation,Matrix.mul_apply,Fin.sum_univ_three]
      fun_prop
    apply ContDiff.prodMk
    · refine contDiff_pi.mpr fun k => ?_
      simp [rotation,mulVec,dotProduct,Fin.sum_univ_three]
      fun_prop
    · refine contDiff_pi.mpr fun k => contDiff_pi.mpr fun l => ?_
      simp [rotation,mulVec,dotProduct,Fin.sum_univ_three]
      fun_prop

theorem smooth_pixel {x : V3} (hx : 0 < x 2) : ContDiffAt ℝ 1 pixel x := by
  refine contDiffAt_pi.mpr fun i => ?_
  exact ContDiffAt.div (f := fun z : V3 => z i.castSucc) (g := fun z => z 2)
    (by fun_prop) (by fun_prop) hx.ne'

theorem observe_smooth {s : World C P} (hs : Physical s) :
    ContDiffAt ℝ 1 observe s := by
  refine ContDiffAt.prodMk ((image_smooth hs.refs).comp (f := Prod.fst) s (by fun_prop))
    (ContDiffAt.prodMk ?_ ?_)
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b => ?_
    exact (image_smooth (hs.links i b)).comp s (side_contDiff i b).contDiffAt
  · refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun b => ?_
    cases b
    · exact (smooth_pixel (hs.points j).1).comp (f := fun t : World C P => t.2.2 j) s (by fun_prop)
    · apply (smooth_pixel (hs.points j).2).comp
        (f := fun t : World C P => rotation t.1 *ᵥ (t.2.2 j-t.1.2.1)) s
      refine contDiffAt_pi.mpr fun k => ?_
      simp [rotation,mulVec,dotProduct,Fin.sum_univ_three]
      fun_prop

end OSG.Probe
