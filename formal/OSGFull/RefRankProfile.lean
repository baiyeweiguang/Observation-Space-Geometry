import OSGFull.RefRankGlobal
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

theorem joint_smooth (hs : visible s) :
    Smooth (Function.uncurry (loss s)) (0,initial s) :=
  (valid_near hs).mono fun _ h => (loss_smooth_at h).of_le le_top

variable [DecidableEq K] [DecidableEq P]

theorem solution (hs : visible s) (he : Exact (orientation s) (sight s)) :
    ∃ z : Params K → Points P, z 0 = initial s ∧ Smooth z 0 ∧ ∀ᶠ x in 𝓝 0,
      valid s x (z x) ∧ IsLocalMin (loss s x) (z x) ∧ profile s x = loss s x (z x) := by
  obtain ⟨z,hz,hz',_,hu⟩ := implicit_stationary (loss s) (joint_smooth hs)
    (stationary s) (fun _ hv => hessian_positive hs he hv)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hu
  refine ⟨z,hz,hz',?_⟩
  filter_upwards [profile_local hs (triangulated hs he) hV,hU] with x hx hx'
  obtain ⟨y,hy,hv,hm,hg⟩ := hx
  have he' : y = z x := h (show (x,y) ∈ U ×ˢ V from ⟨hx',hy⟩) hm.fderiv_eq_zero
  rw [← he']
  exact ⟨hv,hm,hg⟩

theorem profile_smooth (hs : visible s) (he : Exact (orientation s) (sight s)) :
    Smooth (profile s) 0 := by
  obtain ⟨z,hz,hz',hm⟩ := solution hs he
  have hT : Smooth (fun x => (x,z x)) 0 := hz'.mono fun _ h => contDiffAt_id.prodMk h
  have hh : Smooth (Function.uncurry (loss s)) (0,z 0) := by rw [hz]; exact joint_smooth hs
  have h := hh.comp (f := fun x => (x,z x)) hT
  filter_upwards [h,hm.eventually_nhds] with x hx hx'
  exact hx.congr_of_eventuallyEq (hx'.mono fun _ hb => hb.2.2)

theorem profile_min (hs : visible s) (he : Exact (orientation s) (sight s)) :
    IsLocalMin (profile s) 0 := by
  obtain ⟨z,hz,_,hm⟩ := solution hs he
  have eq : profile s 0 = 0 := by rw [hm.self_of_nhds.2.2,hz,loss_origin]
  filter_upwards [hm] with x hx
  rw [eq,hx.2.2]
  exact loss_nonneg _ _ _

end OSG.RefRank
