import OSGFull.NormalVertical
import OSGFull.NormalStation
import OSGFull.MixedBoundComplete
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

set_option maxHeartbeats 600000 in
theorem stationary_form (hk : Smooth K a) (hr : ∀ᶠ b in 𝓝 a, order K b = r) :
    ∃ U V z, Stationary (r := r) K a U V z := by
  obtain ⟨p,q,hp⟩ := biorthogonal (mixed K a) (r := r) hr.self_of_nhds.ge
  obtain ⟨w,hw0,hw,he⟩ := compression hk p q hp hr
  obtain ⟨W,hW0,hW,hL,hR⟩ := shear_inverse hk q
  let z := label K a q w
  let U := left K a q W
  have hu : Smooth U (a.1,0) := left_smooth hk q hW hW0
  have hz0 : z a = 0 := by simp [z,label,hw0,shear_zero]
  have hT : Smooth (fun b : X × Y => (b.1,w b)) a :=
    hw.mono fun _ h => contDiffAt_fst.prodMk h
  have hG : Smooth (shear K a q) (a.1,w a) := by rw [hw0]; exact shear_smooth hk q
  have hz : Smooth z a :=
    (hG.comp (f := fun b : X × Y => (b.1,w b)) hT).mono fun _ h => contDiffAt_snd.comp _ h
  have ht : Tendsto (fun b : X × Y => (b.1,w b)) (𝓝 a) (𝓝 (a.1,0)) := by
    rw [← hw0]; exact hT.atPoint.continuousAt
  have ht' : Tendsto (fun b : X × Y => (b.1,z b)) (𝓝 a) (𝓝 (a.1,0)) := by
    rw [← hz0]; exact continuousAt_fst.prodMk_nhds hz.atPoint.continuousAt
  have du : ∀ᶠ b in 𝓝 a, ∀ u v,
      fderiv ℝ U (b.1,z b) (u,v) = fderiv ℝ K b (u,0) + Leg.pair (w b) v := by
    filter_upwards [he,ht.eventually hL,ht'.eventually (left_near hk q hW hW0 hR)]
      with b hbe hbl hbd
    intro u v
    have hbw : W (b.1,z b) = w b := hbl
    change fderiv ℝ (left K a q W) (b.1,z b) _ = _
    rw [hbd,hbw,← hbe]
    rfl
  have dx : ∀ᶠ b in 𝓝 a, ∀ u, fderiv ℝ U (b.1,z b) (u,0) = fderiv ℝ K b (u,0) := by
    filter_upwards [du] with b hb
    intro u
    rw [hb,map_zero,add_zero]
  have dz : ∀ t, fderiv ℝ z a (combination p t,0) = -t :=
    label_diff hk p q hp hw hw0 he
  obtain ⟨V,hv,hi⟩ := right p hk hu hz hz0 dz dx
  have hs := station p hk hu hv hz hz0 dz dx hi
  have dv : ∀ᶠ b in 𝓝 a, ∀ k, fderiv ℝ V (z b,b.2) (k,0) = -Leg.pair k (w b) := by
    filter_upwards [du,hs] with b hb hs'
    intro k
    have h := hs' k
    rw [hb,show ((0 : X),(0 : Y)) = 0 from rfl,map_zero,zero_add,pair_sym] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨U,V,z,hz0,hu,hv,hz,hi.and hs,?_⟩
  intro h k
  have hh := vertical p hv hz hz0 hw dz (compressed_diff hk p q hp hw hw0 he) dv h k
  rw [hh,add_zero]
  exact left_hessian hk q hW hW0 hR h k

theorem constant_mixed_rank (K : X × Y → ℝ) (a : X × Y) (r : ℕ)
    (hk : Smooth K a) (hr : ∀ᶠ b in 𝓝 a, order K b = r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S T, IsCompact S → IsCompact T → S ∈ 𝓝 a.1 → T ∈ 𝓝 a.2 →
      S ⊆ Metric.closedBall a.1 ρ → T ⊆ Metric.closedBall a.2 ρ → Conclusion K a r S T :=
  normal_count K a r hk hr.self_of_nhds.ge (stationary_form hk hr)

end OSG.Normal
