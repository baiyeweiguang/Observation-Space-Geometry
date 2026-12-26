import OSGFull.ObliqueCurve
open Matrix ObsGeom Set
noncomputable section
namespace OSG.Oblique
variable {K : ℕ} {l u m w C : ℝ}

def tick (K : ℕ) (l u : ℝ) (j : ℕ) := l + (j : ℝ)*((u-l)/K)
def grid (K : ℕ) (l u : ℝ) (f : ℝ → ℝ) :=
  Set.range (fun i : Fin (K+1) => f (tick K l u i.val))
def allowance (C : ℝ) (K : ℕ) := C/(4*(K:ℝ)^2)

theorem grid_bound (f : ℝ → ℝ) : (grid K l u f).ncard ≤ K+1 := by
  unfold grid
  rw [← Set.image_univ]
  apply le_trans (Set.ncard_image_le (Set.finite_univ))
  simp

theorem tick_mem (hK : 0 < K) (h : l ≤ u) {j : ℕ} (hj : j ≤ K) :
    tick K l u j ∈ Icc l u := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have hh : 0 ≤ (u-l)/K := div_nonneg (sub_nonneg.mpr h) hp.le
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ K) hh
  rw [mul_div_cancel₀ _ hp.ne'] at hl
  unfold tick
  linarith

theorem mesh (hK : 0 < K) (h : w ∈ Icc l u) (hu : u-l ≤ 1) :
    ∃ i j : ℕ, i ≤ K ∧ j ≤ K ∧ tick K l u i ≤ w ∧ w ≤ tick K l u j ∧
      tick K l u j-tick K l u i ≤ 1/(K:ℝ) := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have aux (j : ℕ) (hj : j ≤ K) (ha : w ≤ tick K l u j) :
      ∃ i j : ℕ, i ≤ K ∧ j ≤ K ∧ tick K l u i ≤ w ∧ w ≤ tick K l u j ∧
        tick K l u j-tick K l u i ≤ 1/(K:ℝ) := by
    induction j with
    | zero => exact ⟨0,0,hj,hj,by simpa [tick] using h.1,ha,by rw [sub_self];positivity⟩
    | succ j ih =>
      rcases le_total w (tick K l u j) with hb|hb
      · exact ih (by omega) hb
      · refine ⟨j,j+1,by omega,hj,hb,ha,?_⟩
        have eq : tick K l u (j+1) - tick K l u j = (u-l)/K := by
          simp only [tick,Nat.cast_add,Nat.cast_one];ring
        rw [eq]
        exact div_le_div_of_nonneg_right hu hp.le
  exact aux K le_rfl (by rw [tick,mul_div_cancel₀ _ hp.ne',add_sub_cancel];exact h.2)

theorem grid_upper (hK : 0 < K) (h : w ∈ Icc l u) (hu : u-l ≤ 1)
    (hc : 0 ≤ C) {f g : ℝ → ℝ} (hf : curved (Icc l u) C f) (hg : ∀ r ∈ Icc l u, g r ≤ f r)
    (hm : m ∈ lowerBounds (grid K l u g)) : m ≤ f w + allowance C K := by
  obtain ⟨i,j,hi,hj,hl,hr,hd⟩ := mesh hK h hu
  have h₁ := tick_mem hK (h.1.trans h.2) hi
  have h₂ := tick_mem hK (h.1.trans h.2) hj
  have H (j : ℕ) (hj : j ≤ K) : m ≤ f (tick K l u j) :=
    (hm (show g (tick K l u j) ∈ grid K l u g from ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩)).trans
      (hg _ (tick_mem hK (h.1.trans h.2) hj))
  obtain ⟨p,hp⟩ := hf w h
  have ha := sc_endpoints hl hr hc (hp _ h₁) (hp _ h₂)
  apply (le_min (H i hi) (H j hj)).trans (ha.trans ?_)
  apply add_le_add_right
  rw [show allowance C K = C*(1/(K:ℝ))^2/4 by unfold allowance;ring]
  gcongr
  exact sub_nonneg.mpr (hl.trans hr)
end OSG.Oblique
