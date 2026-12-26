import OSGFull.RefRankGram
import OSGFull.LocalSound
open Matrix Module ObsGeom OSG.LocalFamily
namespace OSG.RefRank

/-- Explicit expansion avoids evaluating Finset sums in the kernel. -/
def clearEntry {K : Type} [CommRing K] (q : XYZ K) (i : Axis) (j : DOF) : K :=
  let row := fun k => numerator q k 0 * motion q 0 j +
    numerator q k 1 * motion q 1 j + numerator q k 2 * motion q 2 j
  numerator q 0 i * row 0 + numerator q 1 i * row 1

def clearScale : ℤ := 60^4

def liftPoint (q : XYZ ℤ) : V3 := fun k => (q k : ℝ)

variable {t n : ℕ}
abbrev Col (t : ℕ) := Fin t × DOF
abbrev Row (n : ℕ) := Fin n × Axis

def scaledZ (C : Fin t → XYZ ℤ) (X : Fin n → XYZ ℤ) (r : Row n) (c : Col t) :=
  let q := X r.1 - C c.1
  (clearScale / (q 2)^4) * clearEntry q r.2 c.2

def depthsOK (C : Fin t → XYZ ℤ) (X : Fin n → XYZ ℤ) :=
  allFin fun a => allFin fun i =>
    let z := (X a - C i) 2
    decide (0 < z) && (clearScale / z^4 * z^4 == clearScale)

def checks (C : Fin t → XYZ ℤ) (X : Fin n → XYZ ℤ) (L : Col t → Row n → ℤ) (d : ℤ) :=
  allFin fun i => allFin fun j => allFin fun k =>
  allFin fun a => allFin fun b => allFin fun c =>
    (foldZ fun x => foldZ fun y => L (i,j,k) (x,y) * scaledZ C X (x,y) (a,b,c)) ==
      (if (i,j,k) = (a,b,c) then d else 0)

def realZ (C : Fin t → XYZ ℤ) (X : Fin n → XYZ ℤ) : Matrix (Row n) (Col t) ℝ :=
  Matrix.of fun i j => (scaledZ C X i j : ℝ)

theorem true_certificate {C : Fin t → XYZ ℤ} {X : Fin n → XYZ ℤ}
    {L : Col t → Row n → ℤ} {d : ℤ} (hd : d ≠ 0) (h : checks C X L d = true) :
    Function.Injective (realZ C X).mulVec := by
  simp only [checks,allFin_eq,beq_iff_eq,foldZ_eq] at h
  let B : Matrix (Col t) (Row n) ℝ := Matrix.of fun i j => (L i j : ℝ)
  have he : B * realZ C X = (d : ℝ) • (1 : Matrix (Col t) (Col t) ℝ) := by
    ext ⟨i,j,k⟩ ⟨a,b,c⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [B,realZ,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,mul_ite,mul_one,mul_zero]
    have hv := congrArg (Int.cast (R := ℝ)) (h i j k a b c)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_zero] using hv
  intro u v huv
  have hv := congrArg B.mulVec huv
  rw [mulVec_mulVec,mulVec_mulVec,he,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at hv
  exact smul_right_injective (Col t → ℝ) (show (d : ℝ) ≠ 0 by exact_mod_cast hd) hv

end OSG.RefRank
