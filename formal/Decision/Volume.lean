import Decision.Incidence
import Mathlib.LinearAlgebra.Matrix.SchurComplement
namespace Decision
noncomputable section
open Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem schur_volume (A : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Matrix (Fin 3) (Fin 1) ℝ) (c : Matrix (Fin 1) (Fin 3) ℝ)
    (d : Matrix (Fin 1) (Fin 1) ℝ) [Invertible A] :
    (Matrix.fromBlocks A b c d).det =
    A.det * (d 0 0-(c * ⅟A * b) 0 0) := by
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_fin_one]
  rfl

theorem least_square (B : I → ℝ) (r : I → ℝ)
    (h : ∑ i, B i*r i=0) :
    ∑ i,(r i)^2 ≤ ∑ i,(r i+B i)^2 := by
  have hz : ∑ i,(r i+B i)^2 = (∑ i,(r i)^2)+2*(∑ i,B i*r i)+(∑ i,(B i)^2) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hz,h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

def scatter (w : J → ℝ) (v : J → I → ℝ) (i k : I) := ∑ j,w j*v j i*v j k

theorem compress_moments (w : J → ℝ) (v : J → I → ℝ) (a : I → ℝ) :
    (∑ j,w j*(pair (v j) a)^2) =
      ∑ i, ∑ k, scatter w v i k*a i*a k := by
  unfold scatter pair
  simp_rw [pow_two,sum_mul,mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (f:=fun i j => ∑ k,w j*v j i*v j k*a i*a k)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

omit [Fintype I] in
theorem scatter_add (w z : J → ℝ) (v : J → I → ℝ) (i k : I) :
    scatter (fun j => w j+z j) v i k = scatter w v i k+scatter z v i k := by
  unfold scatter
  simp_rw [add_mul,sum_add_distrib]

theorem normalize_volume (v g b q : ℝ) (hb : 0<b) (h : v=g*q) :
    v/b=g/b*q := by rw [h]; field_simp

theorem monomial_fold (a b c : ℝ) :
    (a+b+c)^2=a^2+b^2+c^2+2*(a*b+a*c+b*c) := by ring

theorem triple_slots : 3*6^3+3*6^2 = (756:ℕ) := by decide

end
end Decision
