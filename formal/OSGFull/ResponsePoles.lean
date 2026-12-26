import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import OSGFull.LocalAnalytic
noncomputable section
open Finset Polynomial Set
namespace OSG.Responses

def D (p a : ℝ) : ℂ[X] := 1 + C (p:ℂ) * (1-C (a:ℂ)*X)^2
def divisor (p a t : ℝ) := 1 + p*(1-a*t)^2
def pole (p a : ℝ) : ℂ := ⟨1/a,1/(a*Real.sqrt p)⟩

theorem real_eval (p a t : ℝ) : (D p a).eval (t:ℂ) = (divisor p a t : ℂ) := by
  simp [D,divisor]

theorem root {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (D p a).eval (pole p a) = 0 := by
  have hs := Real.sqrt_pos.mpr hp
  simp only [D,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one]
  rw [sq]
  apply Complex.ext
  · simp [pole,Complex.mul_re,Complex.mul_im]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  · simp [hp.ne',pole,Complex.mul_im,Complex.mul_re]
    field_simp
    ring

theorem isolated {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ a) :
    (D p b).eval (pole p a) ≠ 0 := by
  intro h
  simp only [D,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,sq] at h
  have hi := congrArg Complex.im h
  simp [hp.ne',pole,Complex.mul_im,Complex.mul_re] at hi
  have hs := Real.sqrt_pos.mpr hp
  field_simp at hi
  exact (mul_ne_zero (mul_ne_zero hb.ne' (sub_ne_zero.mpr hne.symm))
    (by norm_num : (-1:ℝ) + -1 ≠ 0)) (by simpa only [mul_zero,zero_mul] using hi)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def cleared (p : ℝ) (a c : ι → ℝ) : ℂ[X] :=
  ∑ i, C (c i : ℂ) * ∏ j ∈ univ.erase i, D p (a j)

theorem eval_cleared (p : ℝ) (a c : ι → ℝ) (z : ℂ) :
    (cleared p a c).eval z = ∑ i, (c i:ℂ) * ∏ j ∈ univ.erase i, (D p (a j)).eval z := by
  simp [cleared,eval_finset_sum,eval_prod]

theorem independent {p : ℝ} (hp : 0 < p) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hi : Function.Injective a) (c : ι → ℝ)
    (h : cleared p a c = 0) (i : ι) : c i = 0 := by
  have he := eval_cleared p a c (pole p (a i))
  rw [h,eval_zero,Finset.sum_eq_single i] at he
  · have hn : ∏ j ∈ univ.erase i, (D p (a j)).eval (pole p (a i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        isolated hp (ha i) (ha j) (hi.ne (Finset.ne_of_mem_erase hj))
    exact_mod_cast (mul_eq_zero.mp he.symm).resolve_right hn
  · intro j _ hne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne,mem_univ i⟩)
      (root hp (ha i)),mul_zero]
  · simp
end OSG.Responses
