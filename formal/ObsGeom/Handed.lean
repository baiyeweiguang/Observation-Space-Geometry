import ObsGeom.FrameCone
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact removal of two transverse translations and a common handedness
choice for the independent per-camera orthogonal fits. The four real arrays
in patchCost are centered channels. The geometry of the Gram realization is
proved separately in the text. -/
noncomputable section
namespace ObsGeom
open Finset
variable {J I : Type*} [Fintype J] [Fintype I]

theorem transverse_split (r w : J → ℝ) (t t₀ : ℝ)
    (opt : ∑ j, r j * (w j - t₀ * r j) = 0) :
    ∑ j, (w j - t * r j)^2 =
      (∑ j, (w j - t₀ * r j)^2) + (t-t₀)^2 * ∑ j, (r j)^2 := by
  have e (j : J) : (w j - t * r j)^2 =
      (w j - t₀*r j)^2 + (t-t₀)^2 * (r j)^2 -
        (2*(t-t₀))*(r j * (w j-t₀*r j)) := by ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,opt,mul_zero,sub_zero]

theorem transverse_choice (r w : J → ℝ) (h : (∑ j, (r j)^2) ≠ 0) :
    let t := (∑ j, r j*w j)/(∑ j, (r j)^2)
    ∑ j, r j * (w j - t*r j) = 0 := by
  dsimp only
  have aux (t : ℝ) (j : J) : r j * (w j - t*r j) = r j*w j - t*(r j)^2 := by ring
  simp_rw [aux,sum_sub_distrib,← mul_sum, div_mul_cancel₀ _ h,sub_self]

theorem circle_max (a b : ℝ) :
    (∀ x y : ℝ, x^2 + y^2 = 1 → a*x + b*y ≤ √(a^2+b^2)) ∧
    ∃ x y : ℝ, x^2+y^2=1 ∧ a*x+b*y = √(a^2+b^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)
  constructor
  · intro x y h
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have he : (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring
    rw [h,mul_one] at he
    linarith [sq_nonneg (a*y-b*x)]
  · by_cases he : √(a^2+b^2) = 0
    · rw [he] at hs
      have ha : a=0 := by nlinarith [sq_nonneg b]
      exact ⟨1,0,by norm_num,by rw [he,ha];ring⟩
    · refine ⟨a / √(a^2+b^2),b / √(a^2+b^2),?_,?_⟩
      · field_simp
        linarith
      · field_simp
        linarith

def orthoScore (a b c d e : ℝ) : ℝ := √(a^2+b^2+c^2+d^2 + 2*e*(a*d-b*c))

theorem ortho_score (a b c d e : ℝ) (he : e^2=1) :
    orthoScore a b c d e = √((a+e*d)^2+(c-e*b)^2) := by
  unfold orthoScore
  congr 1
  linear_combination -(b^2+d^2)*he

def patchCost (u v s t : J → ℝ) (e x y : ℝ) : ℝ :=
  ∑ j, ((u j-(x*s j-e*y*t j))^2 + (v j-(y*s j+e*x*t j))^2)

def patchValue (u v s t : J → ℝ) (e : ℝ) : ℝ :=
  (∑ j, ((u j)^2+(v j)^2+(s j)^2+(t j)^2)) -
    2 * orthoScore (∑ j,u j*s j) (∑ j,u j*t j) (∑ j,v j*s j) (∑ j,v j*t j) e

theorem patch_expand (u v s t : J → ℝ) (e x y : ℝ) (he : e^2=1) (hxy : x^2+y^2=1) :
    patchCost u v s t e x y = (∑ j, ((u j)^2+(v j)^2+(s j)^2+(t j)^2)) -
    2 * (((∑ j,u j*s j)+e*(∑ j,v j*t j))*x + ((∑ j,v j*s j)-e*(∑ j,u j*t j))*y) := by
  unfold patchCost
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  linear_combination ((s j)^2+e^2*(t j)^2)*hxy + (t j)^2*he

theorem patch_optimum (u v s t : J → ℝ) (e : ℝ) (he : e^2=1) :
    (∀ x y : ℝ, x^2+y^2=1 → patchValue u v s t e ≤ patchCost u v s t e x y) ∧
    ∃ x y : ℝ, x^2+y^2=1 ∧ patchCost u v s t e x y = patchValue u v s t e := by
  unfold patchValue
  rw [ortho_score _ _ _ _ _ he]
  obtain ⟨bound,attain⟩ := circle_max ((∑ j,u j*s j)+e*(∑ j,v j*t j))
    ((∑ j,v j*s j)-e*(∑ j,u j*t j))
  constructor
  · intro x y h
    rw [patch_expand u v s t e x y he h]
    linarith only [bound x y h]
  · obtain ⟨x,y,h,hx⟩ := attain
    exact ⟨x,y,h,by rw [patch_expand u v s t e x y he h,hx]⟩

/-- A single handedness is chosen for the entire collection. The number
of visible points may depend on the camera. -/
theorem common_hand {T : I → Type*} [∀ i, Fintype (T i)]
    (u v s t : (i : I) → T i → ℝ) :
    let f e := ∑ i, patchValue (u i) (v i) (s i) (t i) e
    let g e (x y : I → ℝ) := ∑ i, patchCost (u i) (v i) (s i) (t i) e (x i) (y i)
    (∀ e x y, e^2=1 → (∀ i, (x i)^2+(y i)^2=1) → min (f 1) (f (-1)) ≤ g e x y) ∧
    (∃ e x y, e^2=1 ∧ (∀ i, (x i)^2+(y i)^2=1) ∧ g e x y = min (f 1) (f (-1))) := by
  intro f g
  constructor
  · intro e x y he h
    have hc : min (f 1) (f (-1)) ≤ f e := by
      rcases sq_eq_one_iff.mp he with h₁|h₂
      · rw [h₁]; exact min_le_left _ _
      · rw [h₂]; exact min_le_right _ _
    exact hc.trans (sum_le_sum fun i _ =>
      (patch_optimum (u i) (v i) (s i) (t i) e he).1 (x i) (y i) (h i))
  · have h : ∃ e : ℝ, e^2=1 ∧ f e = min (f 1) (f (-1)) := by
      rcases le_total (f 1) (f (-1)) with h|h
      · exact ⟨1,by norm_num,(min_eq_left h).symm⟩
      · exact ⟨-1,by norm_num,(min_eq_right h).symm⟩
    obtain ⟨e,he,hv⟩ := h
    choose x y hxy heq using fun i => (patch_optimum (u i) (v i) (s i) (t i) e he).2
    exact ⟨e,x,y,he,hxy,(sum_congr rfl fun i _ => heq i).trans hv⟩

open Matrix

/-- The cross determinant is a product of oriented volumes even in
the singular case. The Gram matrix needs no choice of orientation. -/
theorem cross_volume {D : Type*} [Fintype D] (V : Matrix (Fin 3) D ℝ)
    (B C : Matrix D (Fin 3) ℝ) :
    (Bᵀ * (Vᵀ * V) * C).det = (V*B).det * (V*C).det := by
  rw [← det_transpose (V*B),← det_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- A sum of cross determinants recovers the absolute signed sum.
Weights may be zero, so no nonvanishing condition is needed. -/
theorem gram_hand {D : Type*} [Fintype D] (V : Matrix (Fin 3) D ℝ)
    (B : I → Matrix D (Fin 3) ℝ) (w : I → ℝ) :
    √(∑ i, ∑ j, w i*w j*((B i)ᵀ*(Vᵀ*V)*B j).det) =
      |∑ i, w i*(V*B i).det| := by
  rw [← Real.sqrt_sq_eq_abs, sq, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cross_volume]
  ring

theorem shared_profile (base signed : I → ℝ) :
    min (∑ i, (base i - 2*signed i)) (∑ i, (base i + 2*signed i)) =
      (∑ i, base i) - 2*|∑ i, signed i| := by
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rcases le_total 0 (∑ i, signed i) with hp|hn
  · rw [abs_of_nonneg hp,min_eq_left (by linarith)]
  · rw [abs_of_nonpos hn,min_eq_right (by linarith)]
    ring

theorem hand_penalty (P N : ℝ) :
    2*(P+N - |P-N|) = 4*min P N := by
  rcases le_total P N with hp|hn
  · rw [abs_of_nonpos (by linarith : P-N ≤ 0),min_eq_left hp]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ P-N),min_eq_right hn]
    ring
end ObsGeom
