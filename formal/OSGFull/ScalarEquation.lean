import OSGFull.CameraBlock
open Matrix ObsGeom Filter OSG.Border Module
open scoped Topology ContDiff
noncomputable section
namespace OSG.Four

theorem local_equation (x : Pixel) (z : Depth) (h : regular (x,z)) (h₀ : compatible (x,z))
    (hr : finrank ℝ (LinearMap.range (restricted (fderiv ℝ F (x,z))).toLinearMap) = 11)
    (ha : finrank ℝ (LinearMap.range (fderiv ℝ F (x,z)).toLinearMap) = 12) :
    let A := fderiv ℝ F (x,z)
    ∃ c : Pixel → ℝ, ∃ V ∈ 𝓝 z, c x = 0 ∧ ContDiffAt ℝ ∞ c x ∧ fderiv ℝ c x ≠ 0 ∧
      (∀ᶠ u in 𝓝 x, c u = 0 ↔ ∃ v ∈ V, compatible (u,v)) ∧
      ∀ l : Depth →L[ℝ] ℝ, l ≠ 0 → (∀ v, l (restricted A v) = 0) →
        ∃ a : ℝ, a ≠ 0 ∧ ∀ d, l (A (d,0)) = a * fderiv ℝ c x d := by
  have hdim : finrank ℝ Depth = 12 := by simp [Depth,Index]
  have ds : Function.Surjective (fderiv ℝ F (x,z)).toLinearMap :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (ha.trans hdim.symm))
  let p : Depth →L[ℝ] ℝ := ContinuousLinearMap.proj (0,0)
  obtain ⟨U,hU,W,hW,hinc⟩ := mem_nhds_prod_iff.mp (regular_open h)
  obtain ⟨c,V,hV,hsub,hc,hd,hne,hf,hn⟩ :=
    hypersurface F x z _ p scaling rfl ((lift _ h).mpr h₀) f_smooth.contDiffAt
      (by rw [hr,hdim]) ds W hW
  refine ⟨c,V,hV,hc,hd,hne,?_,hn⟩
  filter_upwards [hf,hU] with u hu hu'
  rw [hu]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  exact lift _ (hinc (show (u,v) ∈ U ×ˢ W from ⟨hu',hsub hv⟩))
end OSG.Four
