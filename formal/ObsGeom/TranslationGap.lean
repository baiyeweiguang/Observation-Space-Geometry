import ObsGeom.TwoRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Strict separation between a 2-camera, 3-point pinhole reprojection
problem and its linear-span generalized eigenvalue relaxation.
The generating script is untrusted. All identities are checked below. -/
noncomputable section
namespace ObsGeom
open Matrix
set_option maxHeartbeats 6500000

def bladeDen (i j k p q r w : ℝ) : ℝ :=
  (i)^2 +
  (-i + p)^2 +
  (-j)^2 +
  (j - p)^2 +
  (-i + q)^2 +
  (i - p - q + w)^2 +
  (j - r)^2 +
  (-j + p + r - w)^2 +
  (k)^2 +
  (-k + q)^2 +
  (-k + r)^2 +
  (k - q - r + w)^2

def bladeNum (i j k p q r w : ℝ) : ℝ :=
  (-p)^2 +
  (p - w)^2 +
  (i)^2 +
  (-i + p)^2 +
  (-j + r)^2 +
  (j - p - r + w)^2 +
  (i + j - p)^2 +
  (-i - j + p + q + r - w)^2 +
  (i - k)^2 +
  (-i + k + p - r)^2 +
  (-j - k + r)^2 +
  (j + k - p - q - r + w)^2

def bladeRel (i j _k p q r w : ℝ) : ℝ := -i*r+i*w+j*q-p*q

theorem decomposable_rel (a b c t : ℝ) :
    bladeRel (a*b) (a*c) (b*c) (t*a) (t*b) (t*c) (t*t) = 0 := by
  unfold bladeRel
  ring

theorem relaxed_witness :
    bladeNum (-1) 2 (-1) 0 1 1 0 = 8 ∧ bladeDen (-1) 2 (-1) 0 1 1 0 = 38 ∧
    bladeRel (-1) 2 (-1) 0 1 1 0 ≠ 0 ∧ (8:ℝ)/38 < 1/4 := by
  norm_num [bladeNum,bladeDen,bladeRel]

theorem blade_certificate (i j k p q r w : ℝ) :
    0 ≤ 4 * bladeNum i j k p q r w - bladeDen i j k p q r w + 4 * bladeRel i j k p q r w := by
  have eq : 4 * bladeNum i j k p q r w - bladeDen i j k p q r w + 4 * bladeRel i j k p q r w =
      (20:ℝ) * (i + 2 * j/5 - 2 * k/5 - 7 * p/10 - q/10 - r/10 + w/4)^2 +
      (84/5:ℝ) * (j + 2 * k/3 - p/2 - 13 * q/42 - 43 * r/42 + 15 * w/28)^2 +
      (4/3:ℝ) * (k + q/2 + r/2 - 3 * w/4)^2 +
      (14:ℝ) * (p + q/14 - 3 * r/14 - 3 * w/7)^2 +
      (25/14:ℝ) * (q + 19 * r/25 - w)^2 +
      (32/175:ℝ) * (r + 25 * w/16)^2 +
      (11/8:ℝ) * (w)^2 := by
    unfold bladeNum bladeDen bladeRel
    ring
  rw [eq]
  positivity

def rowA (a b t : ℝ) : Fin 6 → ℝ := ![a,t-a,-b,b-t,0,0]
def rowB (a c t : ℝ) : Fin 6 → ℝ := ![a,t-a,0,0,-c,c-t]
def dataX : Fin 6 → ℝ := ![1,0,1,1,0,0]
def dataY : Fin 6 → ℝ := ![1,0,0,1,1,0]

theorem blade_den_formula (a b c t : ℝ) :
    delta2 (rowA a b t) (rowB a c t) =
    bladeDen (a*b) (a*c) (b*c) (t*a) (t*b) (t*c) (t*t) := by
  simp [delta2,rowA,rowB,bladeDen,dotProduct,Fin.sum_univ_succ]
  ring

theorem blade_num_formula (a b c t : ℝ) :
    numerator2 (rowA a b t) (rowB a c t) dataX +
    numerator2 (rowA a b t) (rowB a c t) dataY =
    bladeNum (a*b) (a*c) (b*c) (t*a) (t*b) (t*c) (t*t) := by
  simp [numerator2,rowA,rowB,bladeNum,dataX,dataY,dotProduct,Fin.sum_univ_succ]
  ring

theorem two_view_gap (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x y : Fin 6 → ℝ) (h₁ : rowA a b t ⬝ᵥ x = 0) (h₂ : rowB a c t ⬝ᵥ x = 0)
    (h₃ : rowA a b t ⬝ᵥ y = 0) (h₄ : rowB a c t ⬝ᵥ y = 0) :
    (1:ℝ)/4 ≤ (dataX-x) ⬝ᵥ (dataX-x) + (dataY-y) ⬝ᵥ (dataY-y) := by
  have hd : 0 < delta2 (rowA a b t) (rowB a c t) := by
    rw [blade_den_formula]
    unfold bladeDen
    positivity
  have h := blade_certificate (a*b) (a*c) (b*c) (t*a) (t*b) (t*c) (t*t)
  rw [decomposable_rel, ← blade_num_formula, ← blade_den_formula] at h
  have hx := normal2_lower _ _ dataX x hd h₁ h₂
  have hy := normal2_lower _ _ dataY y hd h₃ h₄
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [h,hx,hy]

def translatedChannel (a b c t X Y Z d : ℝ) : Fin 6 → ℝ :=
  ![X/a,(X-d)/(a-t),Y/b,(Y-d)/(b-t),Z/c,(Z-d)/(c-t)]

theorem translated_closes (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < a-t) (he : 0 < b-t) (hf : 0 < c-t) (X Y Z d : ℝ) :
    rowA a b t ⬝ᵥ translatedChannel a b c t X Y Z d = 0 ∧
    rowB a c t ⬝ᵥ translatedChannel a b c t X Y Z d = 0 := by
  simp [rowA,rowB,translatedChannel,dotProduct,Fin.sum_univ_succ]
  constructor <;> field_simp <;> ring

/-- All finite, positive-depth translations after placing the first camera at zero. -/
theorem physical_gap (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < a-t) (he : 0 < b-t) (hf : 0 < c-t)
    (X Y Z d X' Y' Z' d' : ℝ) :
    let x := translatedChannel a b c t X Y Z d
    let y := translatedChannel a b c t X' Y' Z' d'
    (1:ℝ)/4 ≤ (dataX-x) ⬝ᵥ (dataX-x) + (dataY-y) ⬝ᵥ (dataY-y) := by
  obtain ⟨h₁,h₂⟩ := translated_closes a b c t ha hb hc hd he hf X Y Z d
  obtain ⟨h₃,h₄⟩ := translated_closes a b c t ha hb hc hd he hf X' Y' Z' d'
  exact two_view_gap a b c t ha hb _ _ h₁ h₂ h₃ h₄
end ObsGeom
