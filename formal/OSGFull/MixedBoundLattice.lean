import OSGFull.MixedBoundBase
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


theorem separated (h : ℝ) (hh : 0 < h) {a b : ℕ} (hab : a ≠ b) :
    h ≤ |(a:ℝ)*h - (b:ℝ)*h| := by
  have hm : ∀ k l : ℕ, k < l → h ≤ (l:ℝ) * h - (k:ℝ) * h := by
    intro k l hkl
    have hs : (k:ℝ) + 1 ≤ (l:ℝ) := by exact_mod_cast hkl
    nlinarith
  rcases lt_or_gt_of_ne hab with h₁|h₁
  · rw [abs_sub_comm]
    exact (hm _ _ h₁).trans (le_abs_self _)
  · exact (hm _ _ h₁).trans (le_abs_self _)

theorem lattice (r : ℕ) (δ h : ℝ) (hδ : 0 < δ) (hh : 0 < h) :
    ∃ n : ℕ, δ/h ≤ n ∧ ∃ p : (Fin r → Fin n) → Coord r,
      (∀ i, p i ∈ Metric.closedBall (0 : Coord r) δ) ∧
      ∀ i j, i ≠ j → h ≤ ‖p j - p i‖ := by
  let n := ⌊δ/h⌋₊ + 1
  let p (i : Fin r → Fin n) (k : Fin r) : ℝ := (i k).val * h
  refine ⟨n,?_,p,?_,?_⟩
  · simpa [n] using (Nat.lt_floor_add_one (δ / h)).le
  · intro i
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro k
    have h₁ : (i k).val ≤ ⌊δ/h⌋₊ := Nat.le_of_lt_succ (i k).isLt
    have h₂ : ((i k).val : ℝ) ≤ δ/h :=
      (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by positivity))
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ p i k by unfold p; positivity)]
    exact (le_div_iff₀ hh).mp h₂
  · intro i j hij
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
    apply le_trans _ (norm_le_pi_norm (p j - p i) k)
    rw [Real.norm_eq_abs]
    exact separated h hh (fun e => hk (Fin.ext e.symm))

theorem cardinality (r m : ℕ) (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (h : ∀ n : ℕ, ∀ p : (Fin r → Fin n) → Coord r,
      (∀ i, p i ∈ Metric.closedBall (0 : Coord r) δ) →
      (∀ i j, i ≠ j → 4 * Real.sqrt ε ≤ ‖p j - p i‖) → Fintype.card (Fin r → Fin n) ≤ m) :
    (δ / 4) ^ r * (Real.sqrt ε)⁻¹ ^ r ≤ (m:ℝ) := by
  obtain ⟨n,hn,p,hp,hs⟩ := lattice r δ (4 * Real.sqrt ε) hδ (by positivity)
  have h₁ := h n p hp hs
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h₁
  rw [← mul_pow,show δ / 4 * (Real.sqrt ε)⁻¹ = δ / (4 * Real.sqrt ε) by ring]
  apply (pow_le_pow_left₀ (by positivity) hn r).trans
  exact_mod_cast h₁

end OSG.MixedBound
