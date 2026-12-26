import OSGFull.WidthCollision
open ObsGeom Finset Metric
noncomputable section
namespace OSG.Width
variable {r n d : ℕ} {x : Knots r}

theorem box_norm : x ∈ box r ↔ ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp [box,abs_le]

theorem boundary_coord (hx : ‖x‖ = 1) : ∃ i, x i = -1 ∨ x i = 1 := by
  have hr : 0 < r := by
    by_contra! he
    have hx' : x = 0 := by funext i;exact (he.not_gt (Nat.zero_lt_of_lt i.isLt)).elim
    simp [hx'] at hx
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun i => ‖x i‖) univ_nonempty
  have he : ‖x i‖ = 1 := by
    apply le_antisymm ((norm_le_pi_norm x i).trans hx.le)
    rw [← hx]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ _)
  rw [Real.norm_eq_abs] at he
  exact ⟨i,by rcases le_total (x i) 0 with h|h
              · rw [abs_of_nonpos h] at he;left;linarith
              · rw [abs_of_nonneg h] at he;exact Or.inr he⟩

theorem antipodal_error (hn : r ≤ n) (hx : ‖x‖ = 1) (z : ℝ → ℝ) {e : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, |average (family n x) s - z s| ≤ e)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, |average (family n (-x)) s - z s| ≤ e) :
    lower r ≤ e := by
  have hb := box_norm.mpr hx.le
  obtain ⟨i,hi|hi⟩ := boundary_coord hx
  · exact collision hn hb i hi z hf hg
  · apply collision hn (box_neg hb) i (by simp [hi]) z hg
    simpa using hf

/-- Any improvement over the claimed lower bound would produce a continuous map
on the closed (d+1)-cube separating every antipodal pair on its boundary. -/
theorem width_obstruction (hd : 2 ≤ d) (hn : d < n) (h : width n d < lower (d+1)) :
    ∃ f : Knots (d+1) → Knots d, ContinuousOn f (closedBall 0 1) ∧
      ∀ x ∈ sphere 0 1, f x ≠ f (-x) := by
  have hp : 0 < n := by omega
  obtain ⟨e,he,hl⟩ := exists_lt_of_csInf_lt ⟨_,construct hp hd⟩ h
  obtain ⟨_,enc,henc,dec,hdec⟩ := he
  refine ⟨enc ∘ family n,henc.comp (family_cont n (d+1)).continuousOn ?_,?_⟩
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    exact family_legal _ (box_norm.mpr hx)
  · intro x hx eq
    rw [mem_sphere,dist_zero_right] at hx
    have hb := box_norm.mpr hx.le
    simp only [Function.comp_apply] at eq
    apply hl.not_ge
    apply antipodal_error hn hx (dec (enc (family n x))) (hdec _ (family_legal n hb))
    rw [eq]
    exact hdec _ (family_legal n (box_neg hb))
end OSG.Width
