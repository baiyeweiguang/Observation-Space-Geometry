import OSGFull.AntipodeWidth
open OSG.Width Filter Asymptotics
open scoped Topology
noncomputable section
namespace OSG.Antipode

theorem dimension_order : (fun ε : ℝ => (dimension ε : ℝ)) =Θ[𝓝[>] 0]
    (fun ε : ℝ => ε ^ (-(1/3:ℝ))) := by
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1/46656 :=
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/46656)
  constructor
  · refine IsBigO.of_bound 9 ?_
    filter_upwards [hh] with ε h
    have hp : 0 ≤ ε ^ (-(1/3:ℝ)) := (rate_pos h.1).le
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (uniform_rate h.1 h.2).2
  · refine IsBigO.of_bound 12 ?_
    filter_upwards [hh] with ε h
    have hp : 0 ≤ ε ^ (-(1/3:ℝ)) := (rate_pos h.1).le
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [(uniform_rate h.1 h.2).1]

theorem capacity :
    (∀ n d : ℕ, 2 ≤ d → d < n →
      1/(128*((d:ℝ)+1)^3) ≤ width n d ∧
        width n d ≤ 32/(27*((((d+1)/3 : ℕ):ℝ))^3)) ∧
    ((fun ε : ℝ => (dimension ε : ℝ)) =Θ[𝓝[>] 0] (fun ε : ℝ => ε ^ (-(1/3:ℝ)))) :=
  ⟨fun _ _ hd hn => width_bounds hd hn,dimension_order⟩

end OSG.Antipode
