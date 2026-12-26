import OSGFull.MixedBoundMVT
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


theorem hessian_bound (K : X → ℝ) (S : Set X) (hs : IsCompact S)
    (h : ∀ p ∈ S, ContDiffAt ℝ 2 K p) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ K) p‖ ≤ L := by
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ K)) S := by
    intro p hp
    exact (((h p hp).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ K)) hc
  exact ⟨max L 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun p hp => (hL p hp).trans (le_max_left _ _)⟩

theorem affine_twice (K : X → ℝ) (x d : X) (t : ℝ)
    (h : ContDiffAt ℝ 2 K (x + t • d)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ K (x + s • d) d)
      (fderiv ℝ (fderiv ℝ K) (x + t • d) d d) t := by
  have hh := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hh' : HasDerivAt (fun s : ℝ => fderiv ℝ K (x + s • d))
      (fderiv ℝ (fderiv ℝ K) (x + t • d) d) t :=
    hh.comp_hasDerivAt t (affine_deriv x d t)
  exact derivative_eval hh' d

theorem affine_error (K : X → ℝ) (x d : X) (L : ℝ) (hl : 0 < L)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 K (x + t • d) ∧
      ‖fderiv ℝ (fderiv ℝ K) (x + t • d)‖ ≤ L)
    (hm : IsLocalMin (fun t : ℝ => K (x + t • d)) 0) :
    K (x + d) ≤ K x + L * ‖d‖ ^ 2 := by
  let f := fun t : ℝ => K (x + t • d)
  let g := fun t : ℝ => fderiv ℝ K (x + t • d) d
  let b := fun t : ℝ => fderiv ℝ (fderiv ℝ K) (x + t • d) d d
  have hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    exact ((h t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (affine_deriv x d t)
  have hz : g 0 = 0 := hm.hasDerivAt_eq_zero (hf 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Ioo_subset_Icc_self hs))
  have hg : ∀ s ∈ Icc (0:ℝ) t, HasDerivAt g (b s) s :=
    fun s hs => affine_twice K x d s (h s ⟨hs.1,hs.2.trans ht.2.le⟩).1
  obtain ⟨s,hs,he'⟩ := exists_hasDerivAt_eq_slope g b ht.1
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Ioo_subset_Icc_self hs))
  have hb : b s ≤ L * ‖d‖ ^ 2 := by
    let B := fderiv ℝ (fderiv ℝ K) (x + s • d)
    have hB : ‖B‖ ≤ L := (h s ⟨hs.1.le,(hs.2.trans ht.2).le⟩).2
    calc
      _ ≤ ‖B d d‖ := le_abs_self _
      _ ≤ ‖B d‖ * ‖d‖ := (B d).le_opNorm d
      _ ≤ ‖B‖ * ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_right (B.le_opNorm d) (norm_nonneg _)
      _ ≤ L * ‖d‖ ^ 2 := by rw [sq,← mul_assoc]; gcongr
  have hle : g t ≤ L * ‖d‖ ^ 2 := by
    rw [hz,sub_zero,sub_zero] at he'
    rw [← (eq_div_iff ht.1.ne').mp he']
    exact (mul_le_mul_of_nonneg_right hb ht.1.le).trans
      (mul_le_of_le_one_right (by positivity) ht.2.le)
  simp only [f,one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  linarith

end OSG.MixedBound
