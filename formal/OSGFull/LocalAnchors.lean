import OSGFull.LocalScale
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily

theorem anchorsZ (r : Row Unit Unit) : areaZ r ≠ 0 := by
  rcases r with ⟨⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟨⟩,⟨⟩⟩,i⟩ <;> revert i <;> decide +kernel +revert

theorem castArea (r : Row Unit Unit) : (areaZ r : ℝ) =
    areaSq (off (castQ (sceneZ r 0)) 0 1) (off (castQ (sceneZ r 0)) 0 2) := by
  simp [areaSq,areaZ,scalar3,dotProduct,Fin.sum_univ_three,off,castQ]

theorem anchors (r : Row Unit Unit) : checkArea r (samples witness) ≠ 0 := by
  have h := castArea r
  rw [castScene] at h
  have hc : cloud (atTile r) 0 = fun j => samples witness (edgeOf r (0,j)) :=
    funext (lift_sample visible_witness.2.2.1 r 0)
  have hs (a b : V3) : areaSq ((4:ℝ) • a) ((4:ℝ) • b) = 256 * areaSq a b := by
    simp only [areaSq,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [hc] at h
  simp only [off,Pi.smul_apply,← smul_sub,hs] at h
  change (areaZ r : ℝ) = 256 * checkArea r (samples witness) at h
  intro he
  rw [he,mul_zero] at h
  exact anchorsZ r (by exact_mod_cast h)

end OSG.LocalFamily
