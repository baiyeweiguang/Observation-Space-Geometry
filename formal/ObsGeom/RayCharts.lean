import ObsGeom.RayOblique
import Mathlib.Tactic.Linarith
noncomputable section
namespace ObsGeom

/-- The unnormalized depth ratio is r=z/w and L=1/w.
    x,y,v and a,b,c are scalar dot products in the epipolar frame. -/
def rcLoss (r L x y v a b c e : ℝ) :=
  (L*x-r+a)^2 + ((L*y+1)/r-b)^2 + (L*v-r*c+e)^2/(1+r^2)

def rcSmall (r t x y v a b c e : ℝ) :=
  ((r*t-1)*x-y*(r-a))^2 + (y*(t-b))^2 +
  ((r*t-1)*v-y*(r*c-e))^2/(1+r^2)

theorem rc_chart {r y : ℝ} (hr : 0 < r) (hy : y < 0)
    (t x v a b c e : ℝ) :
    y^2 * rcLoss r ((r*t-1)/y) x y v a b c e = rcSmall r t x y v a b c e := by
  unfold rcLoss rcSmall
  have hn : y ≠ 0 := ne_of_lt hy
  have hp : 0 < 1 + r^2 := by positivity
  field_simp
  ring

theorem rc_inverse {r L y t : ℝ} (hy : y < 0) (ht : 1+L*y = r*t) :
    (r*t-1)/y = L := by
  exact (div_eq_iff (ne_of_lt hy)).mpr (by linarith)

theorem rc_chart_sign {r y t D : ℝ} (hd : 0 < D) (hr : 0 ≤ r)
    (hu : r ≤ 1/(2*D)) (ht : t ≤ D) (hy : y < 0) :
    0 < (r*t-1)/y := by
  have h := (le_div_iff₀ (show 0 < 2*D by positivity)).mp hu
  exact div_pos_of_neg_of_neg (by linarith [mul_le_mul_of_nonneg_left ht hr]) hy

theorem rc_guard {r y t L D : ℝ} (hd : 0 < D) (hr : 0 ≤ r) (hu : r ≤ 1/(2*D))
    (ht : t ≤ D) (hl : 0 < L) (hm : L ≤ 2*D) (he : 1+L*y = r*t) :
    y ≤ -(1/(4*D)) := by
  have h := (le_div_iff₀ (show 0 < 2*D by positivity)).mp hu
  have h1 : L*y ≤ -1/2 := by linarith [mul_le_mul_of_nonneg_left ht hr]
  have hn : y ≤ 0 := by
    by_contra! hp
    linarith [mul_pos hl hp]
  have h2 := mul_le_mul_of_nonpos_right hm hn
  rw [le_neg,div_le_iff₀ (show 0 < 4*D by positivity)]
  linarith

theorem rc_gram {r L x y v a b c e k : ℝ} (hr : 0 < r)
    (hk : 0 < k) (hn : k^2=1+r^2)
    (H : ℝ) (h :
      H = ((L*x-r+a)/k/(1/k))^2 + ((L*y+1-r*b)/k/(r/k))^2 +
            ((L*v-r*c+e)/k)^2) :
    H = rcLoss r L x y v a b c e := by
  rw [h]
  unfold rcLoss
  rw [← hn]
  field_simp

theorem rc_endpoint {t D y : ℝ} (hd : 0 < D) (ht : t ≤ D) (hy : y < 0) :
    0 < ((0:ℝ)*t-1)/y :=
  rc_chart_sign hd le_rfl (by positivity) ht hy

end ObsGeom
