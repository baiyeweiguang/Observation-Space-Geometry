import OSGFull.ProbeBoundaryInverse
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

/-- Oriented Gram-Schmidt on the first two rows. -/
def secondRow (U : Fin 3 → V3) := (U 0 ⨯₃ U 1) ⨯₃ U 0
def rowChart (U : Fin 3 → V3) := U 0 ≠ 0 ∧ secondRow U ≠ 0
def ortho (U : Fin 3 → V3) : Fin 3 → V3 :=
  fun i => frame (dir (U 0)) (dir (secondRow U)) i

theorem dir_unit {x : V3} (hx : x ≠ 0) : dir x ⬝ᵥ dir x = 1 := by
  rw [dir,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← mul_inv,len,Real.mul_self_sqrt (dot_nonzero3 x hx).le,inv_mul_cancel₀ (dot_nonzero3 x hx).ne']

theorem ortho_proper {U : Fin 3 → V3} (h : rowChart U) : Proper (Matrix.of (ortho U)) := by
  have he : dir (U 0) ⬝ᵥ dir (secondRow U) = 0 := by
    rw [dir,dir,smul_dotProduct,dotProduct_smul]
    simp only [secondRow,dot_cross_self,smul_zero]
  have ha : areaSq (dir (U 0)) (dir (secondRow U)) = 1 := by
    simp [areaSq,dir_unit h.1,dir_unit h.2,he]
  change Proper (frame (dir (U 0)) (dir (secondRow U)))
  refine ⟨Matrix.mul_eq_one_comm.mpr ?_, (frame_det _ _).trans ha⟩
  rw [frame_gram,dir_unit h.1,dir_unit h.2,he,ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem orthonormal {U : Fin 3 → V3} (h : Proper (Matrix.of U)) (i j : Fin 3) :
    U i ⬝ᵥ U j = if i = j then 1 else 0 :=
  (congrArg (fun M : M3 => M i j) (Matrix.mul_eq_one_comm.mp h.1)).trans Matrix.one_apply

theorem secondRow_eq {U : Fin 3 → V3} (h : Proper (Matrix.of U)) : secondRow U = U 1 := by
  simp [secondRow,cross_cross_eq_smul_sub_smul,orthonormal h]

theorem rowChart_of_proper {U : Fin 3 → V3} (h : Proper (Matrix.of U)) : rowChart U := by
  have hn (i : Fin 3) : U i ≠ 0 := by
    intro e
    have he := orthonormal h i i
    simp [e] at he
  exact ⟨hn 0,by rw [secondRow_eq h]; exact hn 1⟩

theorem ortho_eq {U : Fin 3 → V3} (h : Proper (Matrix.of U)) : ortho U = U := by
  have hd : U 2 ⬝ᵥ (U 0 ⨯₃ U 1) = 1 := by
    rw [triple_product_permutation,triple_product_eq_det]
    have he' : Matrix.of ![U 0,U 1,U 2] = Matrix.of U := by
      ext i j
      fin_cases i <;> rfl
    exact (congrArg Matrix.det he').trans h.2
  have hc : U 0 ⨯₃ U 1 = U 2 := by
    by_contra he
    have hpos := dot_nonzero3 _ (sub_ne_zero.mpr he)
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm _ (U 2),hd,cross_dot_cross]
      at hpos
    norm_num [orthonormal h] at hpos
  have hx (i) : dir (U i) = U i := by simp [dir,len,orthonormal h]
  funext i
  rw [ortho,secondRow_eq h,hx,hx]
  fin_cases i
  · rfl
  · rfl
  · exact hc

end OSG.Probe
