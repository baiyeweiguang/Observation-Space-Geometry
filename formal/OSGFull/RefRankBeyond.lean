import OSGFull.RefRankDirect
import OSGFull.NormalGradient
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable [DecidableEq K] [DecidableEq P]
    {z : Params K → Points P} {F : Params K → ℝ}

theorem Profile.near (h : Profile s z F) (hs : visible s) :
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ 2 F x ∧
      ∀ i j : K, i ≠ j → ∀ d e,
        second F x (basisVector j e) (basisVector i d) =
          (mixedLeft s x (z x) i).col d ⬝ᵥ fderiv ℝ z x (basisVector j e) := by
  have ht : Tendsto (fun x => (x,z x)) (𝓝 0) (𝓝 (0,z 0)) :=
    tendsto_id.prodMk_nhds h.smooth.continuousAt
  filter_upwards [ht.eventually ((h.regular hs).eventually (by norm_num)),
    h.smooth.eventually (by norm_num),h.optimum.eventually_nhds] with x hL hz hm
  have he : F =ᶠ[𝓝 x] fun a => joint s (a,z a) := hm.mono fun _ ha => ha.2
  have hc := hL.comp (f := fun a => (a,z a)) x (contDiffAt_id.prodMk hz)
  refine ⟨hc.congr_of_eventuallyEq he,?_⟩
  intro i j hij d e
  rw [envelope_second (L := joint s) (z := z) hL hz (hm.mono fun _ ha => ha.1) he,
    ← mixedLeft_pair,show (basisVector j e,fderiv ℝ z x (basisVector j e)) =
      (basisVector j e,(0:Points P)) + (0,fderiv ℝ z x (basisVector j e)) by simp]
  have h0 := direct_zero hL hij d e
  unfold second at *
  rw [map_add,ContinuousLinearMap.add_apply,h0,zero_add]

omit [DecidableEq K] in
theorem symm_second {x : Params K} (h : ContDiffAt ℝ 2 F x) (v w : Params K) :
    second F x v w = second F x w v := h.isSymmSndFDerivAt (by norm_num) v w

end OSG.RefRank
