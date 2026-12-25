import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Continuation, averaging and the unique centered representative. -/
noncomputable section
namespace Seam
open Finset Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuation {U V : Set E} {f g : E → ℝ}
    (hu : IsPreconnected U) (hv : IsOpen V) (ne : V.Nonempty) (sub : V ⊆ U)
    (a : AnalyticOnNhd ℝ f U) (b : AnalyticOnNhd ℝ g U) (eq : Set.EqOn f g V) :
    Set.EqOn f g U := by
  obtain ⟨x,hx⟩ := ne
  apply a.eqOn_of_preconnected_of_eventuallyEq b hu (sub hx)
  exact Filter.eventually_of_mem (hv.mem_nhds hx) (fun _ hy => eq hy)

variable {I J : Type*} [Fintype I] [Fintype J]

def avg (w f : I → ℝ) := ∑ i, w i * f i

theorem anchor_const (w : I → ℝ) (h : ∑ i, w i = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by
  rw [avg,← sum_mul,h,one_mul]

theorem anchor_add (w f g : I → ℝ) :
    avg w (fun i => f i+g i) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem anchor_shift (w f : I → ℝ) (h : ∑ i, w i = 1) (c : ℝ) :
    avg w (fun i => f i-c) = avg w f-c := by
  simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,h,one_mul]

theorem centered (w f : I → ℝ) (h : ∑ i, w i = 1) :
    avg w (fun i => f i-avg w f) = 0 := by
  rw [anchor_shift w f h,sub_self]

theorem unique_split (w f d : I → ℝ) (a : ℝ) (h : ∑ i, w i = 1)
    (hw : avg w d = 0) (hf : ∀ i, f i = a + d i) :
    a = avg w f ∧ ∀ i, d i = f i - avg w f := by
  have ha : avg w f = a := by
    calc
      _ = avg w (fun i => a+d i) := congrArg (avg w) (funext hf)
      _ = a := by rw [anchor_add w (fun _ => a) d,anchor_const w h,hw,add_zero]
  exact ⟨ha.symm,fun i => by linarith [hf i]⟩

theorem common_refinement (p : I → J → ℝ) (w : I → ℝ) (v : J → ℝ)
    (f : I → ℝ) (g : J → ℝ) (row : ∀ i, ∑ j, p i j = w i)
    (col : ∀ j, ∑ i, p i j = v j) :
    (∑ i, ∑ j, p i j*(f i+g j)) = avg w f+avg v g := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [avg,← sum_mul,row]
  rw [sum_comm]
  simp only [avg,← sum_mul,col]

theorem project_error (w f g : I → ℝ) (e : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) (he : ∀ i, |f i-g i| ≤ e) :
    |avg w f-avg w g| ≤ e := by
  rw [avg,avg,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i*f i-w i*g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*e := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (he i) (hw i)
    _ = e := by rw [← sum_mul,h,one_mul]

end Seam
