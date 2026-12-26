import OSGFull.MixedBoundBase
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

def combination (p : Fin r → X) : Coord r →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ∑ i, u i • p i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }

theorem combination_apply (p : Fin r → X) (u : Coord r) :
    combination p u = ∑ i, u i • p i := rfl

theorem sup_squared (u : Coord r) : ‖u‖ ^ 2 ≤ ∑ i, u i ^ 2 := by
  have hn : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hn).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) hn).mpr
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

variable [FiniteDimensional ℝ Y]

theorem biorthogonal (M : X →L[ℝ] Y →L[ℝ] ℝ)
    (hr : r ≤ finrank ℝ (LinearMap.range M.toLinearMap)) :
    ∃ (p : Fin r → X) (q : Fin r → Y), ∀ i j,
      M (p i) (q j) = if i = j then 1 else 0 := by
  let W := LinearMap.range M.toLinearMap
  let b := Module.finBasis ℝ W
  let k := Fin.castLE hr
  have h : ∀ i, ∃ p, M p = (b (k i) : Y →L[ℝ] ℝ) := fun i => (b (k i)).property
  choose p hp using h
  have hx : ∀ j, ∃ q, ∀ i, M (p i) q = if i = j then 1 else 0 := by
    intro j
    obtain ⟨l,hl⟩ := (b.coord (k j)).exists_extend
    let c : (Module.Dual ℝ Y) ≃ₗ[ℝ] (Y →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    obtain ⟨q,hq⟩ := (Module.evalEquiv ℝ Y).surjective (l.comp c.toLinearMap)
    refine ⟨q,?_⟩
    intro i
    rw [hp]
    have hv := DFunLike.congr_fun hq (c.symm (b (k i)))
    change (b (k i) : Y →L[ℝ] ℝ) q = l (c (c.symm (b (k i)))) at hv
    rw [hv,LinearEquiv.apply_symm_apply]
    change l.comp W.subtype (b (k i)) = _
    rw [hl,Basis.coord_apply,Basis.repr_self_apply]
    simp [k]
  choose q hq using hx
  exact ⟨p,q,fun i j => hq j i⟩

theorem directions (M : X →L[ℝ] Y →L[ℝ] ℝ)
    (hr : r ≤ finrank ℝ (LinearMap.range M.toLinearMap)) :
    ∃ (P : Coord r →L[ℝ] X) (Q : Coord r →L[ℝ] Y),
      ∀ u, M (P u) (Q u) ≤ -(‖u‖ ^ 2) := by
  obtain ⟨p,q,h⟩ := biorthogonal M hr
  refine ⟨combination p,-combination q,?_⟩
  intro u
  have he : M (combination p u) (combination q u) = ∑ i, u i ^ 2 := by
    rw [combination_apply,combination_apply,map_sum M,ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [map_sum,h,pow_two]
  rw [ContinuousLinearMap.neg_apply,map_neg,he]
  exact neg_le_neg (sup_squared u)

end OSG.MixedBound
