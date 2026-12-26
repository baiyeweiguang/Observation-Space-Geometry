import OSGFull.AntipodeSphere
open OSG.Width Metric Filter
open scoped Topology
noncomputable section
namespace OSG.Antipode
variable {n d : ℕ}

/-- Borsuk-Ulam for the boundary of the unit cube with the supremum norm.
Only continuity on the boundary is needed. -/
theorem borsuk_ulam (f : Point (d+1) → Point d) (hf : ContinuousOn f (sphere 0 1)) :
    ∃ x ∈ sphere 0 1, f x = f (-x) := by
  by_contra! hs
  let z := fun x => f x - f (-x)
  have hn : Set.MapsTo (fun x : Point (d+1) => -x) (sphere 0 1) (sphere 0 1) := by
    intro x hx
    simpa [mem_sphere,dist_zero_right] using hx
  have hz : ContinuousOn z (sphere 0 1) := hf.sub (hf.comp continuous_neg.continuousOn hn)
  have hp (x) (hx : x ∈ sphere 0 1) : ‖z x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs x hx))
  refine no_odd_map (fun x => ‖z x‖⁻¹ • z x) ((hz.norm.inv₀ hp).smul hz)
    (fun x _ => ?_) (fun x hx => ?_)
  · have e : z (-x) = -z x := by simp [z]
    dsimp only
    rw [e,norm_neg,smul_neg]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (hp x hx)]

theorem no_separation (d : ℕ) : ¬separation d := by
  rintro ⟨f,hf,hs⟩
  obtain ⟨x,hx,he⟩ := borsuk_ulam f (hf.mono sphere_subset_closedBall)
  exact hs x hx he

theorem lower_bound (hd : 2 ≤ d) (hn : d < n) :
    1 / (128 * ((d:ℝ)+1)^3) ≤ width n d := by
  have h := (width_or_separation hd hn).resolve_right (no_separation _)
  simpa only [lower,Nat.cast_add,Nat.cast_one] using h

theorem width_bounds (hd : 2 ≤ d) (hn : d < n) :
    1 / (128 * ((d:ℝ)+1)^3) ≤ width n d ∧
    width n d ≤ 32 / (27 * ((((d+1)/3 : ℕ) : ℝ))^3) :=
  ⟨lower_bound hd hn,upper_bound (by omega) hd⟩

theorem uniform_rate {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/46656) :
    ε ^ (-(1/3:ℝ)) / 12 ≤ (dimension ε : ℝ) ∧
    (dimension ε : ℝ) ≤ 9 * ε ^ (-(1/3:ℝ)) := by
  obtain ⟨hh,h⟩ := rate_alternative he hu
  exact ⟨h.resolve_right (no_separation _),hh⟩

end OSG.Antipode
