import OSGFull.LiftBoundLogic
open Filter Set Polynomial Topology
noncomputable section
namespace OSG.LiftBound

/-- An isolated output of a real formula over a coefficient ring is algebraic.
Only the finite tests from path projection are used. -/
theorem isolated (R : Type) [CommRing R] [Algebra R ℝ]
    (H : (R[X] →+* ℝ) → Prop) (h : Tame H) (y : ℝ)
    (hy : H (extend (algebraMap R ℝ) y))
    (hu : ∀ z, H (extend (algebraMap R ℝ) z) → z=y) : IsAlgebraic R y := by
  by_contra ht
  obtain ⟨S,hS⟩ := h
  have hf : ∀ᶠ z in 𝓝 y, ∀ p ∈ S, aeval z p = (0:ℝ) → p=0 := by
    rw [eventually_all_finset]
    intro p _
    by_cases hp : p=0
    · exact Eventually.of_forall fun _ _ => hp
    have hn : aeval y p ≠ (0:ℝ) := fun he => ht ⟨p,hp,he⟩
    have hc : Continuous (fun z : ℝ => aeval z p) := p.continuous_aeval
    exact (hc.continuousAt.eventually_ne hn).mono fun _ h h' => False.elim (h h')
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hf
  let x : Curve := fun t => y + (t:ℝ)*(r/2)
  let e : EvalPath R[X] := fun t => extend (algebraMap R ℝ) (x t)
  have he : Regular e := by
    intro p
    have hc : Continuous x := by unfold x;fun_prop
    have hp : Continuous (fun z : ℝ => aeval z p) := p.continuous_aeval
    exact hp.comp hc
  have hg : Fixed e S := by
    intro p hp s t hz
    have hd : dist (x s) y < r := by
      rw [Real.dist_eq,abs_lt]
      unfold x
      constructor <;> nlinarith [s.property.1,s.property.2]
    have hz' := hs hd p hp hz
    rw [hz']
    exact map_zero _
  let t₀ : Time := ⟨0,le_rfl,zero_le_one⟩
  let t₁ : Time := ⟨1,zero_le_one,le_rfl⟩
  have eq : x t₀ = y := by simp [x,t₀]
  have h₀ : H (e t₀) := by unfold e;rw [eq];exact hy
  have h₁ := hu (x t₁) ((hS e he hg t₀ t₁).mp h₀)
  simp only [x,t₁,one_mul] at h₁
  linarith

end OSG.LiftBound
