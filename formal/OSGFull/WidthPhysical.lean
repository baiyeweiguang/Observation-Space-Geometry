import OSGFull.WidthRate
open ObsGeom Metric
noncomputable section
namespace OSG.Width
variable {n d : ℕ}

theorem physical_average (hn : 0 < n) {x : Knots n} (hx : admissible x)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    (Hinge.atPose s ∈ boSub (Hinge.scene x) (n*t) ↔ average x s < t) ∧
    (Hinge.atPose s ∈ boLower (boSub (Hinge.scene x)) (n*t) ↔ average x s < t) := by
  obtain ⟨ha,hb,_⟩ := Hinge.full_profile (s := s) (a := x)
    (fun i => by linarith [hs.2,(hx i).1])
  rw [ha,hb,average,div_lt_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm t]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem physical_upper (hn : 0 < n) (hd : 2 ≤ d) :
    let ε := upper ((d+1)/3)
    ∃ enc : Knots n → Knots d, ContinuousOn enc {x | admissible x} ∧
      ∃ dec : Knots d → ℝ → ℝ, ∀ x, admissible x → ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t,
      (dec (enc x) s + ε < t → Hinge.atPose s ∈ boLower (boSub (Hinge.scene x)) (n*t)) ∧
      (Hinge.atPose s ∈ boLower (boSub (Hinge.scene x)) (n*t) → dec (enc x) s - ε < t) := by
  obtain ⟨_,enc,hc,dec,he⟩ := construct hn hd
  refine ⟨enc,hc,dec,fun x hx s hs t => ?_⟩
  rw [(physical_average hn hx hs t).2]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he x hx s hs)
  constructor <;> intro h <;> linarith

/-- A separating encoder induces a continuous odd map from the cube boundary
to the unit sphere in one fewer dimension. -/
theorem odd_map (h : separation d) :
    ∃ g : Knots (d+1) → Knots d, ContinuousOn g (sphere 0 1) ∧
      (∀ x, g (-x) = -g x) ∧ ∀ x ∈ sphere 0 1, ‖g x‖ = 1 := by
  obtain ⟨f,hf,hs⟩ := h
  let z := fun x => f x - f (-x)
  have hn : Set.MapsTo (fun x : Knots (d+1) => -x) (sphere 0 1) (closedBall 0 1) := by
    intro x hx
    simpa [mem_closedBall,dist_zero_right] using
      (show ‖x‖ ≤ 1 by rw [mem_sphere,dist_zero_right] at hx;exact hx.le)
  have hz : ContinuousOn z (sphere 0 1) :=
    (hf.mono sphere_subset_closedBall).sub
      (hf.comp continuous_neg.continuousOn hn)
  have hp (x) (hx : x ∈ sphere 0 1) : ‖z x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs x hx))
  refine ⟨fun x => ‖z x‖⁻¹ • z x,(hz.norm.inv₀ hp).smul hz,fun x => ?_,fun x hx => ?_⟩
  · have e : z (-x) = -z x := by simp [z]
    dsimp only
    rw [e,norm_neg,smul_neg]
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (hp x hx)]

theorem odd_if_better (hd : 2 ≤ d) (hn : d < n) (h : width n d < lower (d+1)) :
    ∃ g : Knots (d+1) → Knots d, ContinuousOn g (sphere 0 1) ∧
      (∀ x, g (-x) = -g x) ∧ ∀ x ∈ sphere 0 1, ‖g x‖ = 1 :=
  odd_map (width_obstruction hd hn h)
end OSG.Width
