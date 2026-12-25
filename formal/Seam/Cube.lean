import Seam.Anchor

/-! Finite sign transforms. Orthogonality is a hypothesis in arbitrary dimension. -/
noncomputable section
namespace Seam
open Finset
variable {I : Type*} [Fintype I]

def synth (W : I → I → ℝ) (a : I → ℝ) (i : I) := ∑ j, W i j*a j

theorem analyze [DecidableEq I] (W : I → I → ℝ) (d : ℝ)
    (ortho : ∀ i j, ∑ k, W k i * W k j = if i=j then d else 0)
    (a : I → ℝ) (i : I) :
    ∑ k, W k i * synth W a k = d*a i := by
  simp only [synth,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,ortho,ite_mul,zero_mul]
  simp

theorem cube_unique [DecidableEq I] (W : I → I → ℝ) (d : ℝ) (hd : d ≠ 0)
    (ortho : ∀ i j, ∑ k, W k i * W k j = if i=j then d else 0)
    (a b : I → ℝ) (h : ∀ k, synth W a k=synth W b k) : a=b := by
  funext i
  apply mul_left_cancel₀ hd
  rw [← analyze W d ortho,← analyze W d ortho]
  exact sum_congr rfl (fun k _ => by rw [h k])

theorem tensor_pair (x y a b : ℝ) :
    (x+a)*(y+b)-(x-a)*(y+b)-(x+a)*(y-b)+(x-a)*(y-b)=4*a*b := by ring

theorem four_corners (p q r s : ℝ) :
    let a := (p+q+r+s)/4
    let b := (p+q-r-s)/4
    let c := (p-q+r-s)/4
    let d := (p-q-r+s)/4
    a+b+c+d=p ∧ a+b-c-d=q ∧ a-b+c-d=r ∧ a-b-c+d=s := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem sign_sum (x y : ℝ) (hy : 0 ≤ y) :
    min (x+y) (x-y) = x-y := min_eq_right (by linarith)

theorem merged_jump (a b c d : ℝ) :
    (b+d)-(a+c)=(b-a)+(d-c) := by ring

theorem swap_min {a b : ℝ} (h : a ≤ b) :
    min a b + min (-a) (-b) = -(b-a) := by
  rw [min_eq_left h,min_eq_right (neg_le_neg h)]
  ring

theorem no_kink_cancellation (w g : I → ℝ) (hw : ∀ i, 0<w i)
    (h : ∑ i, w i * |g i| = 0) : ∀ i, g i=0 := by
  have h' := (sum_eq_zero_iff_of_nonneg
    (s:=univ) (f:=fun i => w i*|g i|) (fun i _ => mul_nonneg (hw i).le (abs_nonneg _))).mp h
  intro i
  exact abs_eq_zero.mp ((mul_eq_zero.mp (h' i (mem_univ _))).resolve_left (hw i).ne')

end Seam
