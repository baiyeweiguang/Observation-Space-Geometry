import OSGFull.AntipodeRefine
import OSGFull.WidthPhysical
open Finset Metric
noncomputable section
namespace OSG.Antipode
variable {d : ℕ}

theorem axis_norm (i : Fin d) : ‖axis i‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)) ?_
  · unfold axis;split <;> simp
  · simpa [axis] using norm_le_pi_norm (axis i) i

variable [Nonempty (Fin d)]
theorem exists_peak (v : Point d) : ∃ i, ∀ j, v j ≤ v i := by
  obtain ⟨i,_,h⟩ := exists_max_image univ v univ_nonempty
  exact ⟨i,fun j => h j (mem_univ j)⟩

/-- The maximizing coordinate depends only on the absolute values. This fixes
the same index at antipodal points, including ties. -/
def select (v : Point d) := (exists_peak (mag v)).choose
def label (v : Point d) : Color d := (select v, decide (0 ≤ v (select v)))

theorem select_abs (v : Point d) (hv : ‖v‖ = 1) : |v (select v)| = 1 := by
  obtain ⟨j,hj⟩ := Width.boundary_coord hv
  have he : |v j| = 1 := by cases hj with
    | inl e => simp [e]
    | inr e => simp [e]
  have hh : |v j| ≤ |v (select v)| := (exists_peak (mag v)).choose_spec j
  rw [he] at hh
  exact le_antisymm (by rw [← Real.norm_eq_abs];exact (norm_le_pi_norm v _).trans hv.le) hh

theorem label_opp (v : Point d) (hv : ‖v‖=1) : label (-v) = opp (label v) := by
  have h : mag (-v) = mag v := by funext i;simp [mag]
  have he : select (-v) = select v := congrArg (fun w => (exists_peak w).choose) h
  have hp : v (select v) ≠ 0 := by
    intro e
    have ht := select_abs v hv
    simp [e] at ht
  simp only [label,opp,he,Pi.neg_apply,Prod.mk.injEq,true_and]
  rcases lt_or_gt_of_ne hp with h'|h'
  · simp [not_le.mpr h',neg_nonneg.mpr h'.le]
  · simp [h'.le,not_le.mpr (neg_neg_of_pos h')]

theorem label_close (x y : Point d) (hx : ‖x‖ = 1) (h : dist x y < 1)
    (he : (label x).1 = (label y).1) : label x = label y := by
  change select x = select y at he
  simp only [label,← he,Prod.mk.injEq,true_and]
  have h₁ := select_abs x hx
  have h₂ : |x (select x) - y (select x)| < 1 := by
    have ht := (dist_pi_le_iff (dist_nonneg (x := x) (y := y))).mp le_rfl (select x)
    rw [Real.dist_eq] at ht
    exact ht.trans_lt h
  obtain ⟨ha,hb⟩ := abs_lt.mp h₂
  rcases le_total 0 (x (select x)) with hx'|hx'
  · rw [abs_of_nonneg hx'] at h₁
    simp [hx',show 0 ≤ y (select x) by linarith]
  · rw [abs_of_nonpos hx'] at h₁
    simp [show ¬0 ≤ x (select x) by linarith,show ¬0 ≤ y (select x) by linarith]

omit [Nonempty (Fin d)] in
theorem no_odd_map (g : Point (d+1) → Point d) (hc : ContinuousOn g (sphere 0 1))
    (ho : ∀ x ∈ sphere 0 1, g (-x) = -g x) (hu : ∀ x ∈ sphere 0 1, ‖g x‖ = 1) :
    False := by
  obtain ⟨i,_⟩ := Width.boundary_coord (hu (axis 0)
    (by rw [mem_sphere,dist_zero_right,axis_norm]))
  haveI : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨ε,he,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere _ _).uniformContinuousOn_of_continuous hc) 1 one_pos
  have ha : ∀ x ∈ sphere 0 1, label (g (-x)) = opp (label (g x)) := by
    intro x hx
    rw [ho x hx,label_opp (g x) (hu x hx)]
  obtain ⟨x,hx,y,hy,hxy,hi,hne⟩ := tucker (fun x => label (g x)) ha he
  exact hne (label_close _ _ (hu x hx) (hh x hx y hy hxy) hi)

end OSG.Antipode
