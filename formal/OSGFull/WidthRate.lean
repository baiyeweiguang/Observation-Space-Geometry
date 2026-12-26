import OSGFull.WidthDimension
open ObsGeom Metric
noncomputable section
namespace OSG.Width

def separation (d : ℕ) :=
  ∃ f : Knots (d+1) → Knots d, ContinuousOn f (closedBall 0 1) ∧
    ∀ x ∈ sphere 0 1, f x ≠ f (-x)

theorem width_or_separation {d n : ℕ} (hd : 2 ≤ d) (hn : d < n) :
    lower (d+1) ≤ width n d ∨ separation d := by
  rcases le_or_gt (lower (d+1)) (width n d) with h|h
  · exact Or.inl h
  · exact Or.inr (width_obstruction hd hn h)

theorem rate_obstruction {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/46656)
    (h : (dimension ε : ℝ) < rate ε / 12) : separation (dimension ε + 2) := by
  let d := dimension ε + 2
  have hd : 2 ≤ d := by unfold d;omega
  have hr : 36 ≤ rate ε := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 36)
      (rate_pos he).le (by decide : 3 ≠ 0)).mp
    rw [rate_cube he,le_div_iff₀ he]
    linarith
  have hs : 6*((d+1 : ℕ):ℝ) < rate ε := by
    simp only [d,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith
  have hv := (pow_lt_pow_left₀ hs (by positivity) (by decide : 3 ≠ 0))
  rw [mul_pow,rate_cube he] at hv
  have hh : 128*((d+1 : ℕ):ℝ)^3 < 1/ε := by
    have hf : 0 < ((d+1 : ℕ):ℝ)^3 := by positivity
    linarith
  have hb : ε < lower (d+1) := by
    rw [lower,lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ he] at hh
    rwa [mul_comm]
  have hl : minDim (d+1) ε ≤ d :=
    (min_le he (Nat.succ_pos d)).trans (show dimension ε ≤ d by unfold d;omega)
  exact width_obstruction hd (Nat.lt_succ_self d)
    (((dim_spec he _ _).mp hl).trans_lt hb)

/-- Explicit constants for the dimension estimate, with the unresolved
topological alternative isolated on the indicated boundary. -/
theorem rate_alternative {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/46656) :
    (dimension ε : ℝ) ≤ 9 * rate ε ∧
    (rate ε/12 ≤ (dimension ε : ℝ) ∨ separation (dimension ε + 2)) := by
  refine ⟨dim_upper he (by linarith),?_⟩
  rcases le_or_gt (rate ε/12) (dimension ε : ℝ) with h|h
  · exact Or.inl h
  · exact Or.inr (rate_obstruction he hu h)

end OSG.Width
