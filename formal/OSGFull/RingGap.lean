import OSGFull.RingClosure
open Matrix ObsGeom Set Metric Finset
noncomputable section
namespace OSG.Ring
variable {n : ℕ}
def cost (Z Y : Data n) := ∑ i, ∑ j, ∑ b, ∑ k, (Z i j b k - Y i j b k)^2

theorem dominates (Z Y : Data n) (i : Fin n) (j : Fin 6) (b : Bool) (k : Fin 3) :
    (Z i j b k - Y i j b k)^2 ≤ cost Z Y := by
  let f := fun i j b k => (Z i j b k - Y i j b k)^2
  apply le_trans (single_le_sum (f := f i j b) (fun k _ => sq_nonneg _) (mem_univ k))
  apply le_trans (single_le_sum (f := fun b => ∑ k, f i j b k)
    (fun b _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ b))
  apply le_trans (single_le_sum (f := fun j => ∑ b, ∑ k, f i j b k)
    (fun j _ => sum_nonneg fun b _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ j))
  exact single_le_sum (f := fun i => ∑ j, ∑ b, ∑ k, f i j b k)
    (fun i _ => sum_nonneg fun j _ => sum_nonneg fun b _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ i)

theorem close (Z : Data n) (h : ¬∃ δ : ℝ, 0 < δ ∧ ∀ Y, legal Y → δ ≤ cost Z Y) :
    Z ∈ closure {Y | legal Y} := by
  push_neg at h
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨Y,hY,he⟩ := h ((ε/2)^2) (by positivity)
  refine ⟨Y,hY,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_eq_norm]
  simp only [Data,pi_norm_le_iff_of_nonneg (half_pos hε).le,Pi.sub_apply,Real.norm_eq_abs]
  intro i j b k
  have hl := (dominates Z Y i j b k).trans he.le
  rw [abs_le];constructor <;> nlinarith

theorem strict_gap (Q : Fin n → M3) (hq : ∀ i, roll (Q i)) (hc : prefixR Q n ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y, legal Y → δ ≤ cost (target Q) Y := by
  by_contra h
  obtain ⟨z,hz⟩ := limit _ (close _ h)
  have he : rel z = Q := by
    funext i
    obtain ⟨hr,hh,ha⟩ := hz.2 i
    exact force_roll _ _ hr (hq i) (z i).2 hh ha
  exact hc (he ▸ hz.1)

theorem ring_iff (Q : Fin n → M3) (hq : ∀ i, roll (Q i)) :
    (IsGLB (cost (target Q) '' {Y | legal Y}) 0 ↔ prefixR Q n = 1) ∧
    (prefixR Q n = 1 → legal (target Q) ∧ cost (target Q) (target Q) = 0) := by
  have h0 : cost (target Q) (target Q) = 0 := by simp [cost]
  refine ⟨⟨fun hg => ?_,fun he => ?_⟩,fun h => ⟨exact_fit Q hq h,h0⟩⟩
  · by_contra h
    obtain ⟨δ,hd,hl⟩ := strict_gap Q hq h
    exact hd.not_ge (hg.2 (by rintro u ⟨Y,hY,rfl⟩; exact hl Y hY))
  · apply IsLeast.isGLB
    refine ⟨⟨_,exact_fit Q hq he,h0⟩,?_⟩
    rintro _ ⟨Y,_,rfl⟩
    unfold cost
    positivity
end OSG.Ring
