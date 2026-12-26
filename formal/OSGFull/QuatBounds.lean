import OSGFull.QuatSelection
open Matrix ObsGeom OSG.Packing OSG.Oblique Set
noncomputable section
namespace OSG.Quat

theorem coefficients {Y σ d : ℝ} (hd : large Y σ d) :
    Fintype.card Terms ≤ 8085 ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n t : V3) (R : M3), Proper R →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Pair),
        (∀ i, Valid (scene (rig n t R) (p i)) Y σ) →
        ∀ c, ∀ a ∈ branches p d c, ∃ f : Coef, ‖f‖ ≤ B ∧
          ∀ z, component (evaluate n) a z = f ⬝ᵥ kernel c (chart n c z) := by
  obtain ⟨K,hK⟩ := (ambient_compact hd).exists_bound_of_continuousOn
    (f := fun a => a) continuousOn_id
  let B := |K|
  have hb : 0 ≤ B := abs_nonneg _
  refine ⟨feature_count.2,B,hb,fun n t R hr ι _ _ p hv c a ha => ?_⟩
  let f : Coef := fun j => mean fun i => a i c j
  have bound (i : ι) (j : Terms) : |a i c j| ≤ B := by
    have hk : ‖a i‖ ≤ B :=
      (hK (a i) (included n t R hr (p i) c (hv i) (ha i))).trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg hb).mp ((pi_norm_le_iff_of_nonneg hb).mp hk c) j
  refine ⟨f,?_,fun z => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact abs_le.mpr
      ⟨(mean_const (I := ι) (-B)).symm.le.trans (mean_mono fun i => (abs_le.mp (bound i j)).1),
       (mean_mono fun i => (abs_le.mp (bound i j)).2).trans (mean_const B).le⟩
  · have he (i : ι) : evaluate n (a i,z) = a i c ⬝ᵥ kernel c (chart n c z) := by
      obtain ⟨m,_,w,_,hw⟩ := ha i
      rw [← hw,value]
      simp [inject]
    unfold component
    simp only [he,mean,dotProduct,f]
    rw [Finset.sum_comm,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul];ring
end OSG.Quat
