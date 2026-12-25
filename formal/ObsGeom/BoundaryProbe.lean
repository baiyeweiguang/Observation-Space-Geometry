import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith

/-! Canonical coordinates: the true baseline is e₃ and the image rays have
    been transformed into the true world frame. The basis is orthonormal. -/
noncomputable section
namespace ObsGeom
open Matrix

def bpRow (a b c d e f g h i x y l : ℝ) :=
  l*x*(a*x + b*y + c) + l*y*(d*x + e*y + f) + (g*x + h*y + i)

theorem bp_eight (a b c d e f g h i : ℝ)
    (r1 : bpRow a b c d e f g h i 1 0 2 = 0)
    (r2 : bpRow a b c d e f g h i (-1) 0 2 = 0)
    (r3 : bpRow a b c d e f g h i 0 1 2 = 0)
    (r4 : bpRow a b c d e f g h i 0 (-1) 2 = 0)
    (r5 : bpRow a b c d e f g h i 1 1 2 = 0)
    (r6 : bpRow a b c d e f g h i 2 0 2 = 0)
    (r7 : bpRow a b c d e f g h i 1 0 3 = 0)
    (r8 : bpRow a b c d e f g h i 0 1 3 = 0) :
    a = 0 ∧ b = -d ∧ c = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 := by
  unfold bpRow at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def bpCross (x y z : ℝ) : M3 := !![0, -z, y; z, 0, -x; -y, x, 0]

theorem bp_infinitesimal {a b c x y k : ℝ}
    (h : bpCross a b c * bpCross 0 0 1 + bpCross x y 0 = k • bpCross 0 0 1) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 ∧ k = 0 := by
  have H : ∀ i j, (bpCross a b c * bpCross 0 0 1 + bpCross x y 0) i j =
      (k • bpCross 0 0 1) i j := fun i j => congrFun (congrFun h i) j
  have A := H 2 0
  have B := H 2 1
  have C := H 0 0
  have X := H 1 2
  have Y := H 0 2
  have K := H 1 0
  simp [bpCross] at A B C X Y K
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- One nonzero transverse coordinate rules out the half-turn and the
    reversed translation. r and t are the two transverse components
    in a chosen direction. z,w and Z,W are positive depth multipliers. -/
theorem bp_signs {r t u v z w Z W k j : ℝ}
    (hr : r ≠ 0) (hz : 0 < z) (hw : 0 < w) (hZ : 0 < Z) (hW : 0 < W)
    (hx : z*r = w*t) (hy : z*u-w*v = 1)
    (hx' : Z*r = k*W*t) (hy' : Z*u-W*v = j)
    (hk : k = 1 ∨ k = -1) (hj : j = 1 ∨ j = -1) :
    k = 1 ∧ j = 1 ∧ Z = z ∧ W = w := by
  have he : Z*w = k*W*z := by
    apply mul_right_cancel₀ hr
    calc
      _ = Z*r*w := by ring
      _ = k*W*(w*t) := by rw [hx']; ring
      _ = _ := by rw [← hx]; ring
  have hk' : k = 1 := by
    rcases hk with e|e
    · exact e
    · rw [e] at he
      linarith [mul_pos hZ hw, mul_pos hW hz]
  rw [hk',one_mul] at he
  have hZ' : Z = j*z := by
    calc
      Z = Z*(z*u-w*v) := by rw [hy,mul_one]
      _ = Z*z*u - (Z*w)*v := by ring
      _ = (Z*u-W*v)*z := by rw [he]; ring
      _ = j*z := by rw [hy']
  have hj' : j = 1 := by rcases hj with e|e <;> first | exact e | rw [e] at hZ'; linarith
  rw [hj',one_mul] at hZ'
  rw [hZ',mul_comm z w] at he
  exact ⟨hk',hj',hZ',(mul_right_cancel₀ hz.ne' he).symm⟩

/-- Signed K₂,₂ loop. Each coefficient is the directional projection
    of a signed ray, and each z is a positive optical depth. -/
theorem bp_loop {a b c d z w s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hz : 0 < z) (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (h : z*a+w*b+s*c+t*d = 0) : False := by
  linarith [mul_pos hz ha,mul_pos hw hb,mul_pos hs hc,mul_pos ht hd]

end ObsGeom
