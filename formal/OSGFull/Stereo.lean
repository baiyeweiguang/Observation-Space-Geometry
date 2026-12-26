import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import OSGFull.Differences
import Mathlib.Tactic.FinCases
noncomputable section
open Matrix ObsGeom
namespace OSG.Tracks
abbrev A (n : ℕ) := Matrix (Coord n) (Coord n) ℝ
def pix (i : Fin 3) : Fin 3 := if i = 2 then 0 else i
def shift (B : ℝ) (i : Fin 3) : ℝ := if i = 2 then B else 0
def camera (B : ℝ) (X : V3) : V3 := fun i => (X (pix i)-shift B i)/X 2

def screen (B : ℝ) (X : V3) : M3 :=
  Matrix.of fun i j => ((if j = pix i then X 2 else 0) -
    (if j = 2 then X (pix i)-shift B i else 0))/(X 2)^2

theorem screen_mul (B : ℝ) (X v : V3) (i : Fin 3) :
    (screen B X *ᵥ v) i = (v (pix i) * X 2 - (X (pix i)-shift B i) * v 2) / (X 2)^2 := by
  fin_cases i <;> simp [screen,mulVec,dotProduct,Fin.sum_univ_three,pix,shift] <;> ring

theorem stereo_derivative (B : ℝ) {z : ℝ → V3} {v : V3} {t : ℝ}
    (hz : HasDerivAt z v t) (hp : 0 < z t 2) :
    HasDerivAt (fun s => camera B (z s)) (screen B (z t) *ᵥ v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  rw [screen_mul]
  exact ((hasDerivAt_pi.mp hz (pix i)).sub_const _).div (hasDerivAt_pi.mp hz 2) hp.ne'

theorem invertible_screen (B : ℝ) (X : V3) (hb : 0 < B) (hz : 0 < X 2) :
    IsUnit (screen B X) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have he : (screen B X).det = B/(X 2)^4 := by
    simp [screen,Matrix.det_fin_three,pix,shift]
    field_simp
    ring
  rw [he]
  positivity

variable {n : ℕ}
def blocks (U : Fin n → M3) : A n :=
  Matrix.of fun p q => if p.1 = q.1 then U p.1 p.2 q.2 else 0
def frame (x : V n) (i : Fin n) : V3 := fun j => x (i,j)
def stack (x : Fin n → V3) : V n := fun p => x p.1 p.2
def view (P : V3) (R : Fin n → M3) (C : Fin n → V3) (i : Fin n) := R i *ᵥ (P-C i)
def rows (B : ℝ) (P : V3) (R : Fin n → M3) (C : Fin n → V3) :=
  blocks fun i => screen B (view P R C i) * R i

theorem action (U : Fin n → M3) (x : V n) (i : Fin n) :
    frame (blocks U *ᵥ x) i = U i *ᵥ frame x i := by
  funext j
  simp [blocks,frame,mulVec,dotProduct,Fintype.sum_prod_type]

theorem blocks_invertible (U : Fin n → M3) (hu : ∀ i, IsUnit (U i)) :
    IsUnit (blocks U) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  ext ⟨i,j⟩
  have he : U i *ᵥ frame x i = U i *ᵥ frame y i := by rw [← action,← action,h]
  exact congrFun (Matrix.mulVec_injective_of_isUnit (hu i) he) j

theorem regular (B : ℝ) (P : V3) (R : Fin n → M3) (C : Fin n → V3)
    (hb : 0 < B) (hr : ∀ i, Proper (R i)) (hz : ∀ i, 0 < view P R C i 2) :
    IsUnit (rows B P R C) ∧ ((rows B P R C)ᵀ * rows B P R C).PosDef := by
  have hi : IsUnit (rows B P R C) := by
    refine blocks_invertible _ fun i => (invertible_screen B _ hb (hz i)).mul ?_
    rw [Matrix.isUnit_iff_isUnit_det,(hr i).2]
    exact isUnit_one
  refine ⟨hi, ?_⟩
  simpa using (Matrix.PosDef.one (n := Coord n) (R := ℝ)).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hi)
end OSG.Tracks
