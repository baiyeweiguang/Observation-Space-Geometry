import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
/-! The determinant quotient for exact reprojection after selecting
independent rows. No condition on the number of columns. -/
noncomputable section
namespace ObsGeom
open Matrix
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

def plusDyad (G : Matrix m m ℝ) (e : m → ℝ) :=
  G + replicateCol Unit e * replicateRow Unit e

theorem det_residual (G : Matrix m m ℝ) (s e : m → ℝ) (h : G *ᵥ s = e) :
    (plusDyad G e).det = G.det * (1 + e ⬝ᵥ s) := by
  have hm : G * replicateCol Unit s = replicateCol Unit e := by
    ext i j
    exact congrFun h i
  rw [plusDyad, ← det_one_add_replicateCol_mul_replicateRow (ι := Unit) s e,
    ← det_mul, Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,hm]

def detCost (N : Matrix m n ℝ) (e : m → ℝ) : ℝ :=
  ((plusDyad (N*Nᵀ) e).det - (N*Nᵀ).det)/(N*Nᵀ).det

theorem det_affine_min (N : Matrix m n ℝ) (y : n → ℝ) (b : m → ℝ)
    (hg : (N*Nᵀ).det ≠ 0) :
    ∃ p, N *ᵥ p = b ∧
      (y-p) ⬝ᵥ (y-p) = detCost N (N *ᵥ y - b) ∧
      ∀ q, N *ᵥ q = b → (y-q) ⬝ᵥ (y-q) =
        detCost N (N *ᵥ y - b) + (p-q) ⬝ᵥ (p-q) := by
  let G := N*Nᵀ
  let e := N *ᵥ y - b
  let s := G⁻¹ *ᵥ e
  have hs : G *ᵥ s = e := by
    unfold s
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),one_mulVec]
  let d := Nᵀ *ᵥ s
  let p := y-d
  have hn : N *ᵥ d = e := by unfold d; rw [mulVec_mulVec]; exact hs
  have hp : N *ᵥ p = b := by unfold p; rw [mulVec_sub,hn]; unfold e; abel
  have hd : d ⬝ᵥ d = detCost N e := by
    have h₀ : d ⬝ᵥ d = e ⬝ᵥ s := by
      calc
        d ⬝ᵥ d = s ⬝ᵥ (N *ᵥ d) := by rw [dotProduct_mulVec s N d,← mulVec_transpose]
        _ = _ := by rw [hn,dotProduct_comm]
    rw [h₀,detCost,det_residual _ s e hs,eq_div_iff hg]
    ring
  refine ⟨p,hp,?_,?_⟩
  · change (y-(y-d)) ⬝ᵥ (y-(y-d)) = _
    rw [sub_sub_cancel]; exact hd
  intro q hq
  have hv : d ⬝ᵥ (p-q) = 0 := by
    unfold d
    rw [mulVec_transpose,← dotProduct_mulVec,mulVec_sub,hp,hq,sub_self,dotProduct_zero]
  have ha : y-q = d+(p-q) := by unfold p; abel
  rw [ha,add_dotProduct,dotProduct_add,dotProduct_add,hv,dotProduct_comm (p-q) d,
      hv,hd,zero_add,add_zero]

theorem det_lower (N : Matrix m n ℝ) (y q : n → ℝ) (b : m → ℝ)
    (hg : (N*Nᵀ).det ≠ 0) (hq : N *ᵥ q = b) :
    detCost N (N *ᵥ y - b) ≤ (y-q) ⬝ᵥ (y-q) := by
  obtain ⟨p,_,_,h⟩ := det_affine_min N y b hg
  rw [h q hq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg ((p-q) i))
end ObsGeom
