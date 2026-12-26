import OSGFull.ManyHigh
open Matrix ObsGeom
noncomputable section
namespace OSG.Many

theorem pivot_contraction (a : Fin 3 → View) :
    let p := (a 0).U *ᵥ ray (a 0)
    let q := (a 0).U *ᵥ crossProduct (Pi.single 2 1) (ray (a 0))
    let n := axis ∘ a
    let d := fun i => rhs (a i) - n i ⬝ᵥ (a 0).C
    p ⬝ᵥ cramer (axes a) (offsets a) (a 0) =
      (a 0).z * (p ⬝ᵥ crossProduct (n 1) (n 2)) +
      d 1 * (n 2 ⬝ᵥ q) - d 2 * (n 1 ⬝ᵥ q) := by
  intro p q n d
  have hd : d 0 = (a 0).z := by
    change (a 0).z + n 0 ⬝ᵥ (a 0).C - n 0 ⬝ᵥ (a 0).C = _
    ring
  have ht (i) : p ⬝ᵥ crossProduct (n i) (n 0) = n i ⬝ᵥ q :=
    pivot_triple _ _
  rw [cramer,cofactor,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change d 0 * (p ⬝ᵥ crossProduct (n 1) (n 2)) +
    d 1 * (p ⬝ᵥ crossProduct (n 2) (n 0)) +
    d 2 * (p ⬝ᵥ crossProduct (n 0) (n 1)) = _
  rw [hd,ht 2,← cross_anticomm (n 1) (n 0),dotProduct_neg,ht 1]
  ring

end OSG.Many
