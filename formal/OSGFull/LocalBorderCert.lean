import OSGFull.LocalScale
import OSGFull.LocalSound
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily

def actual (g : Block) : Matrix (Aux g) (Aux g) ℝ :=
  LinearMap.toMatrix' (border (picture (samples witness)) (cropAll (logZ (samples witness))) g)

theorem entry (g : Block) (i : Fin (width g)) (m : Fin 2) (l : Fin 6) (c : Aux g) :
    matrixR g (i,m,l) c = factor l * actual g (i,pair.symm (m,l)) c := by
  unfold actual
  rw [LinearMap.toMatrix'_apply]
  have hu : (fun k : Aux g => if k = c then (1:ℝ) else 0) = Pi.single c 1 := by
    funext k
    simp [Pi.single_apply]
  rw [hu]
  change (coeffZ g (i,m,l) c : ℝ) = factor l *
    fderiv ℝ F (atTile ⟨g,i⟩) (direction g i c) (pair.symm (m,l))
  rw [F_entry,mul_sub]
  simp only [coeffZ,Int.cast_sub,castShapeDiff,castScene,castMove,scaleShapeDiff]

theorem determinant_of_certificate {g : Block} {B : Aux g → EqIndex g → ℤ} {d : ℤ}
    (hd : d ≠ 0) (h : verify g B d = true) :
    checkDet g (samples witness) ≠ 0 := by
  change (actual g).det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply certified hd h
  funext r
  rcases r with ⟨i,m,l⟩
  have he (u : Aux g → ℝ) : (matrixR g *ᵥ u) (i,m,l) =
      factor l * (actual g *ᵥ u) (i,pair.symm (m,l)) := by
    simp only [mulVec,dotProduct,entry,mul_assoc,Finset.mul_sum]
  rw [he,he,hxy]

end OSG.LocalFamily
