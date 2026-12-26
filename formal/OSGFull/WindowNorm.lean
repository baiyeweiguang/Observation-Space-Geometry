import OSGFull.CloudIdentity
import OSGFull.CloudMotion
import Windows
open Matrix ObsGeom OSG.Cloud Finset
noncomputable section
namespace OSG.Window
variable {I : Type} [Fintype I]
def len (v : V3) := Real.sqrt (v ⬝ᵥ v)
def size (v : I → V3) := Real.sqrt (∑ i, (len (v i))^2)

theorem nn (v : V3) : 0 ≤ len v := Real.sqrt_nonneg _
theorem ss (v : I → V3) : 0 ≤ size v := Real.sqrt_nonneg _
theorem square (v : V3) : (len v)^2 = v ⬝ᵥ v :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => mul_self_nonneg _))
theorem stacked (v : I → V3) : (size v)^2 = ∑ i, (len (v i))^2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
theorem cauchy (u v : V3) : u ⬝ᵥ v ≤ len u * len v := by
  simpa only [dotProduct,len,sq] using Real.sum_mul_le_sqrt_mul_sqrt univ u v
theorem cs (u v : I → V3) : ∑ i, len (u i)*len (v i) ≤ size u * size v :=
  Real.sum_mul_le_sqrt_mul_sqrt univ _ _
theorem mono {a b : ℝ} (h : 0 ≤ b) (h' : a^2 ≤ b^2) : a ≤ b := by nlinarith

theorem tri (u v : V3) : len (u+v) ≤ len u + len v := by
  apply mono (add_nonneg (nn _) (nn _))
  rw [square,add_sq,square,square,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  linarith [cauchy u v]

theorem triangle (u v : I → V3) : size (u+v) ≤ size u + size v := by
  apply mono (add_nonneg (ss _) (ss _))
  rw [stacked,add_sq,stacked,stacked]
  have h : ∑ i, len ((u+v) i)^2 ≤ ∑ i, (len (u i)+len (v i))^2 :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (nn _) (tri (u i) (v i)) _
  refine h.trans ?_
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  linarith [cs u v]

theorem cross_bound (a b : V3) : len (a ⨯₃ b) ≤ len a * len b := by
  apply mono (mul_nonneg (nn _) (nn _))
  rw [mul_pow,square,square,square,cross_dot_cross,dotProduct_comm b a]
  nlinarith [sq_nonneg (a ⬝ᵥ b)]

theorem midpoint (a b : V3) : len (mid a b)^2 ≤ (len a^2 + len b^2)/2 := by
  rw [mid,square,square,square,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm b a]
  have h := sq_nonneg (len (a-b))
  rw [square,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm b a] at h
  linarith

variable {k : ℕ}
abbrev Views (k : ℕ) := Fin (k+1) → V3
abbrev Steps (k : ℕ) := Fin k → V3
def av (x : Views k) (i : Fin k) := mid (x i.castSucc) (x i.succ)

theorem adjacent (x : Views k) :
    (∑ i : Fin k, len (x i.castSucc)^2) ≤ size x ^2 ∧
    (∑ i : Fin k, len (x i.succ)^2) ≤ size x ^2 := by
  rw [stacked]
  constructor
  · rw [Fin.sum_univ_castSucc (fun i => len (x i)^2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Fin.sum_univ_succ (fun i => len (x i)^2)]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem average (x : Views k) : size (av x) ≤ size x := by
  apply mono (ss _)
  rw [stacked]
  refine (sum_le_sum (s := univ) (fun i _ => midpoint (x i.castSucc) (x i.succ))).trans ?_
  rw [← sum_div,sum_add_distrib]
  linarith [(adjacent x).1,(adjacent x).2]
end OSG.Window
