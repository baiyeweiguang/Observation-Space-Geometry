import OSGFull.AntipodeOrder
open ObsGeom OSG.Width Metric
noncomputable section
namespace OSG.Antipode
variable {n d : ℕ}

theorem equal_code (n : ℕ) (enc : Knots n → Knots d)
    (hc : ContinuousOn enc {x | admissible x}) :
    ∃ x : Knots (d+1), ‖x‖ = 1 ∧ enc (family n x) = enc (family n (-x)) := by
  have h : ContinuousOn (enc ∘ family n) (sphere (0 : Knots (d+1)) 1) := by
    refine hc.comp (family_cont _ _).continuousOn ?_
    intro x hx
    rw [mem_sphere,dist_zero_right] at hx
    exact family_legal _ (box_norm.mpr hx.le)
  obtain ⟨x,hx,he⟩ := borsuk_ulam _ h
  rw [mem_sphere,dist_zero_right] at hx
  exact ⟨x,hx,he⟩

theorem lower_all (hn : d < n) : lower (d+1) ≤ width n d := by
  apply le_csInf (budgets_nonempty n d)
  rintro e ⟨_,enc,hc,dec,ha⟩
  obtain ⟨x,hx,he⟩ := equal_code n enc hc
  have hb := box_norm.mpr hx.le
  apply antipodal_error hn hx (dec (enc (family n x))) (ha _ (family_legal _ hb))
  rw [he]
  exact ha _ (family_legal _ (box_neg hb))

/-- A continuous code preserving the full lower profile already needs n
coordinates, even if equality of profiles is requested just on this pose path. -/
theorem exact_dimension (enc : Knots n → Knots d) (hc : ContinuousOn enc {x | admissible x})
    (he : ∀ x y, admissible x → admissible y → enc x = enc y →
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t, Hinge.atPose s ∈ boLower (boSub (Hinge.scene x)) t ↔
        Hinge.atPose s ∈ boLower (boSub (Hinge.scene y)) t) : n ≤ d := by
  by_contra! hn
  obtain ⟨x,hx,h⟩ := equal_code n enc hc
  have h₁ := family_legal n (box_norm.mpr hx.le)
  have h₂ := family_legal n (box_neg (box_norm.mpr hx.le))
  have hh (s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      average (family n x) s = average (family n (-x)) s := by
    have ht (t : ℝ) := he _ _ h₁ h₂ h s hs (n*t)
    have hp : 0 < n := by omega
    simp only [(physical_average hp h₁ hs _).2,(physical_average hp h₂ hs _).2] at ht
    exact le_antisymm (le_of_not_gt (fun hv => lt_irrefl _ ((ht _).mpr hv)))
      (le_of_not_gt (fun hv => lt_irrefl _ ((ht _).mp hv)))
  have hu : lower (d+1) ≤ 0 := antipodal_error hn hx (average (family n x))
    (fun _ _ => by simp) (fun s hs => by rw [hh s hs,sub_self,abs_zero])
  exact (show 0 < lower (d+1) by unfold lower;positivity).not_ge hu
end OSG.Antipode
