import OSGFull.ExposureGlobal
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace OSG.Exposure

theorem identical {n : ℕ} (hn : 0 < n) (a b : ℝ) (u : Fin n → ℝ)
    (h : ∀ i, b ≤ a + n*u i) :
    b ≤ a + ∑ i, u i ∧ (b = a + ∑ i, u i → ∀ i, b = a + n*u i) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : ∑ _i : Fin n, b = n*b := by simp
  have he : ∑ i, (a + n*u i) = n*(a+∑ i,u i) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
    simp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  constructor
  · rw [hb,he] at hsum
    exact (mul_le_mul_iff_right₀ hp).mp hsum
  · intro hq i
    exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => h j)).mp
      (by rw [hb,he,hq]) i (Finset.mem_univ _)

variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem expose (H : X → I → ℝ) (q : X → ℝ) (hh : ContDiffAt ℝ 2 H 0)
    (hz : H 0 = 0) (hi : Function.Injective (fderiv ℝ H 0)) (hq : ContDiffAt ℝ 2 q 0)
    (d : Y → I → ℝ) (legal target : Y → ℝ → Prop) (hn : ∀ y a, legal y a → 0 ≤ a)
    (hr : converges H d q legal target) :
    ∃ v : I → ℝ, ∀ᶠ n : ℕ in atTop, ∀ (y : Fin n → Y) a, (∀ i, legal (y i) a) →
      q 0 + sqerr v/n ≤ a + ∑ i, biased n v (d (y i)) ∧
      (q 0 + sqerr v/n = a + ∑ i, biased n v (d (y i)) ↔
        a = q 0 ∧ ∀ i, target (y i) a ∧ d (y i) = 0) := by
  obtain ⟨v,hv⟩ := expose_one H q hh hz hi hq d legal target hn hr
  refine ⟨v,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hv,eventually_gt_atTop 0]
    with n h hp y a hy
  have hu := fun i => h (y i) a (hy i)
  obtain ⟨hl,he⟩ := identical hp a (q 0 + sqerr v/n) (fun i => biased n v (d (y i)))
    (fun i => (hu i).1)
  refine ⟨hl,?_⟩
  constructor
  · intro eq
    have ht := fun i => (hu i).2 (he eq i)
    exact ⟨(ht ⟨0,hp⟩).2.1,fun i => ⟨(ht i).1,(ht i).2.2⟩⟩
  · rintro ⟨ha,h0⟩
    have hnp : 0 < (n:ℝ) := by exact_mod_cast hp
    have hsum : (n:ℝ) * ∑ i, biased n v (d (y i)) = sqerr v := by
      rw [Finset.mul_sum]
      simp_rw [expansion hnp,fun i => (h0 i).2]
      simp [sqerr]
      field_simp
    rw [ha]
    exact congrArg (q 0 + ·) ((div_eq_iff hnp.ne').mpr (by rw [mul_comm,hsum.symm]))

end OSG.Exposure
