import OSGFull.CycleSlices
import OSGFull.CycleCount
open Matrix ObsGeom Set
noncomputable section
namespace OSG.Cycle
variable {I J E : Type} [Fintype E]
variable (camera : E → I) (point : E → J)

/-- Direct squared reprojection costs of a positive-depth camera graph. Here
    R is world-to-camera, so it is Uᵀ in the cycle equations. -/
def costs (y : Pixels E) : Set ℝ :=
  {d | ∃ (R : I → M3) (C : I → V3) (X : J → V3), (∀ i, Proper (R i)) ∧
    let p := fun e => R (camera e) *ᵥ (X (point e) - C (camera e))
    (∀ e, 0 < p e 2) ∧ d = ∑ e, ((y (.inl e) - p e 0 / p e 2)^2 +
      (y (.inr e) - p e 1 / p e 2)^2)}

theorem distance (y u : Pixels E) :
    (y-u) ⬝ᵥ (y-u) = ∑ e, ((y (.inl e) - u (.inl e))^2 + (y (.inr e) - u (.inr e))^2) := by
  simp only [dotProduct,Fintype.sum_sum_type,Pi.sub_apply,Finset.sum_add_distrib,sq]

theorem image_costs (y : Pixels E) :
    costs camera point y = {d : ℝ | ∃ u : Pixels E,
      calibratedImage camera point (fun e => u (.inl e)) (fun e => u (.inr e)) ∧
      d = (y-u) ⬝ᵥ (y-u)} := by
  ext d
  constructor
  · rintro ⟨R,C,X,hR,hp,hd⟩
    let p := fun e => R (camera e) *ᵥ (X (point e) - C (camera e))
    let u : Pixels E := Sum.elim (fun e => p e 0 / p e 2) (fun e => p e 1 / p e 2)
    exact ⟨u,⟨R,hR,C,X,fun e => ⟨hp e,rfl,rfl⟩⟩,hd.trans (distance y u).symm⟩
  · rintro ⟨u,⟨R,hR,C,X,hx⟩,rfl⟩
    refine ⟨R,C,X,hR,fun e => (hx e).1,?_⟩
    rw [distance]
    apply Finset.sum_congr rfl
    intro e _
    rw [(hx e).2.1,(hx e).2.2]

omit [Fintype E] in
theorem visible_zero :
    calibratedImage camera point (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 1,fun _ => ⟨by simp,by simp⟩,fun _ => 0,fun _ => ![0,0,1],fun e => ?_⟩
  simp

theorem bounded (y : Pixels E) : BddBelow (costs camera point y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,_,rfl⟩
  exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem inhabited (y : Pixels E) : (costs camera point y).Nonempty := by
  rw [image_costs]
  exact ⟨_,0,visible_zero camera point,rfl⟩

/-- The cycle basis and the independent rows in each compatible slice are
    fixed before the measured image y is supplied. The outer optimization is
    a greatest lower bound and need not have an optimizer. -/
theorem graph [DecidableEq E] :
    ∃ B : Matrix (Fin (count camera point)) E ℝ, CycleBasis camera point B ∧
      Nonempty (Active camera B) ∧
      (∀ s : Active camera B, 0 < (reduced camera B s * (reduced camera B s)ᵀ).det ∧
        (∀ u, realizes camera point s.val u ↔ reduced camera B s *ᵥ u = target camera B s)) ∧
      ∀ y : Pixels E, sInf (costs camera point y) = sInf (Set.range (value camera B y)) ∧
        IsGLB (costs camera point y) (sInf (Set.range (value camera B y))) := by
  obtain ⟨B,h⟩ := exists_basis camera point
  obtain ⟨s,_⟩ := (union camera point B h 0).mp (visible_zero camera point)
  refine ⟨B,h,⟨s⟩,fun a => ⟨gram camera B a,fixed_slice camera point B h a⟩,fun y => ?_⟩
  have he := (congrArg sInf (image_costs camera point y)).trans (all_slices camera point B h y)
  refine ⟨he,?_⟩
  rw [← he]
  exact isGLB_csInf (inhabited camera point y) (bounded camera point y)

end OSG.Cycle
