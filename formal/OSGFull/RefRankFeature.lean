import OSGFull.ProbePair
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

abbrev Axis := Fin 3
abbrev DOF := Fin 2 × Axis
abbrev XYZ (K : Type) := Axis → K

/-- Translation columns precede infinitesimal rotation columns. -/
def turn {K : Type} [CommRing K] (q : XYZ K) : Matrix Axis Axis K :=
  !![0,-q 2,q 1; q 2,0,-q 0; -q 1,q 0,0]

def motion {K : Type} [CommRing K] (q : XYZ K) : Matrix Axis DOF K :=
  Matrix.of fun i j => if j.1 = 0 then (1 : Matrix Axis Axis K) i j.2 else turn q i j.2

def numerator {K : Type} [CommRing K] (q : XYZ K) : Matrix (Fin 2) Axis K :=
  !![q 2,0,-q 0; 0,q 2,-q 1]

def lens (q : V3) : Matrix (Fin 2) Axis ℝ := ((q 2)^2)⁻¹ • numerator q

def feature (R : M3) (q : V3) : Matrix Axis DOF ℝ :=
  (lens q * R)ᵀ * (lens q * motion q)

variable {I J P : Type}

/-- A camera records R(X-C). The left factor in each mixed block
    therefore carries the transpose of its world-to-camera rotation. -/
def block (U : I → M3) (q : P → I → V3) : Matrix (P × Axis) (I × DOF) ℝ :=
  Matrix.of fun a i => feature (U i.1) (q a.1 i.1) a.2 i.2

def parallel (C : I → V3) (X : P → V3) :=
  block (fun _ => 1) (fun a i => X a - C i)

def cap (t n : ℕ) := min (6*t) (min (3*n) (2*n*t))

variable [Fintype I] [Fintype P]

theorem factor (U : I → M3) (q : P → I → V3) :
    ∃ A : Matrix (P × Axis) (P × I × Fin 2) ℝ, ∃ B : Matrix (P × I × Fin 2) (I × DOF) ℝ,
      block U q = A * B := by
  classical
  let A : Matrix (P × Axis) (P × I × Fin 2) ℝ :=
    Matrix.of fun a r => if r.1 = a.1 then (lens (q a.1 r.2.1) * U r.2.1)ᵀ a.2 r.2.2 else 0
  let B : Matrix (P × I × Fin 2) (I × DOF) ℝ :=
    Matrix.of fun r i => if r.2.1 = i.1 then (lens (q r.1 i.1) * motion (q r.1 i.1)) r.2.2 i.2 else 0
  refine ⟨A,B,?_⟩
  ext a i
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single i.1]
    · simp only [A,B,block,feature,Matrix.of_apply,ite_true,Matrix.mul_apply]
    · intro j _ hj
      simp [B,hj]
    · simp
  · intro b _ hb
    simp [A,hb]
  · simp

theorem upper (U : I → M3) (q : P → I → V3) :
    (block U q).rank ≤ cap (Fintype.card I) (Fintype.card P) := by
  obtain ⟨A,B,he⟩ := factor U q
  have h1 := (block U q).rank_le_card_width
  have h2 := (block U q).rank_le_card_height
  have h3 := ((Matrix.rank_mul_le_left A B).trans A.rank_le_card_width)
  rw [← he] at h3
  simp only [Fintype.card_prod,Fintype.card_fin,DOF,Axis] at h1 h2 h3
  unfold cap
  exact le_min (by convert h1 using 1; ring)
    (le_min (by convert h2 using 1; ring) (by convert h3 using 1; ring))

end OSG.RefRank
