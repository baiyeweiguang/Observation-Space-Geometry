import OSGFull.RefRankGroups
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {I J P Q : Type} [Fintype I] [Fintype J]
    {C : I → V3} {D : J → V3} {X : P → V3} {Y : Q → V3}

theorem unscaled {r : ℝ} (hr : r ≠ 0) (h : Function.Injective (joined C D X Y r).mulVec) :
    Function.Injective (parallel (group C D r) (group X Y r)).mulVec := by
  classical
  let B := parallel (group C D r) (group X Y r)
  let d : (I ⊕ J) × DOF → ℝ := fun i => colScale r i.2
  have hd : IsUnit (Matrix.diagonal d).det := by
    rw [isUnit_iff_ne_zero,Matrix.det_diagonal,Finset.prod_ne_zero_iff]
    intro i _
    dsimp [d,colScale]
    split <;> simp [hr]
  have he : joined C D X Y r = r • (B * Matrix.diagonal d) := by
    ext a i
    rw [Matrix.smul_apply,mul_diagonal]
    exact entry_formula C D X Y hr _ _ _ _
  have hi : Function.Injective (B * Matrix.diagonal d).mulVec := by
    intro v w hv
    apply h
    rw [he,smul_mulVec,smul_mulVec,hv]
  exact (injective_iff_rank B).mpr ((Matrix.rank_mul_eq_left_of_isUnit_det _ B hd).symm.trans
    ((injective_iff_rank _).mp hi))

omit [Fintype I] [Fintype J] in
theorem moved_near (a : P ⊕ Q) (i : I ⊕ J)
    (h : ∀ a i, (X a - C i) 2 ≠ 0) (g : ∀ a i, (Y a - D i) 2 ≠ 0) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), moved C D X Y a i r 2 ≠ 0 := by
  have hc : Continuous (fun r => moved C D X Y a i r 2) :=
    (continuous_apply 2).comp (moved_smooth C D X Y a i).continuous
  rcases a with a|a <;> rcases i with i|i
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [moved,group,Sum.elim_inl,← smul_sub,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hr (h a i)
  · exact (hc.continuousAt.eventually_ne (by simp [moved,group,offset] :
      moved C D X Y (.inl a) (.inr i) 0 2 ≠ 0)).filter_mono nhdsWithin_le_nhds
  · exact (hc.continuousAt.eventually_ne (by simp [moved,group,offset] :
      moved C D X Y (.inr a) (.inl i) 0 2 ≠ 0)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [moved,group,Sum.elim_inr,add_sub_add_right_eq_sub,
      ← smul_sub,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hr (g a i)

variable [Fintype P] [Fintype Q]

theorem Full.join (h : Full C X) (g : Full D Y) :
    ∃ r : ℝ, r ≠ 0 ∧ Full (group C D r) (group X Y r) := by
  have h0 := joined_zero C D X Y h g
  have hi := injective_near _ (joined_smooth C D X Y) h0
  have hm : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ a i, moved C D X Y a i r 2 ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun i => moved_near a i h.depth g.depth
  have hr : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r,h1,h2,h3⟩ := (hr.and (hm.and (hi.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨r,h1,unscaled h1 h3,h2⟩

theorem combine {i j p q : ℕ} (h : witness i p) (g : witness j q) :
    witness (i+j) (p+q) := by
  obtain ⟨C,X,hc⟩ := h
  obtain ⟨D,Y,hd⟩ := g
  obtain ⟨_,_,he⟩ := hc.join hd
  exact witnessed he (by simp) (by simp)

theorem square (t : ℕ) (ht : 2 ≤ t) : witness t (2*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h2 : t = 2
    · subst t; exact double
    by_cases h3 : t = 3
    · subst t; exact triple
    have hg := combine (ih (t-2) (by omega) (by omega)) double
    rwa [show t-2+2 = t by omega,show 2*(t-2)+4 = 2*t by omega] at hg

end OSG.RefRank
