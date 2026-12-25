import ObsGeom.FrameCone
import Mathlib.Tactic.Linarith

noncomputable section
namespace ObsGeom

def scNorm (a b r : ℝ) := (a+b*r)^2/(1+r^2)
def scWitness (a b r : ℝ) := (b-a*r)/(1+r^2)

theorem sc_identity (a b r w : ℝ) :
    (a+r*w)^2+(b-w)^2 = scNorm a b r + (1+r^2)*(w-scWitness a b r)^2 := by
  have h : 0 < 1+r^2 := by positivity
  unfold scNorm scWitness
  field_simp
  ring

theorem sc_witness_bound (a b x : ℝ) : (scWitness a b x)^2 ≤ a^2+b^2 := by
  have h : 0 < (1+x^2)^2 := by positivity
  unfold scWitness
  rw [div_pow, div_le_iff₀ h]
  linarith [sq_nonneg (a+b*x),mul_nonneg (show 0 ≤ a^2+b^2 by positivity)
     (show 0 ≤ x^2+x^4 by positivity)]

theorem sc_majorant (a b x y : ℝ) :
    scNorm a b y ≤ scNorm a b x +
      2*scWitness a b x*(a+x*scWitness a b x)*(y-x)+(a^2+b^2)*(y-x)^2 := by
  let w := scWitness a b x
  have hx : (a+x*w)^2+(b-w)^2=scNorm a b x := by
    rw [sc_identity]
    simp [w]
  have hy : scNorm a b y ≤ (a+y*w)^2+(b-w)^2 := by
    rw [sc_identity]
    exact le_add_of_nonneg_right (by positivity)
  have hw : w^2 ≤ a^2+b^2 := sc_witness_bound _ _ _
  change scNorm a b y ≤ scNorm a b x + 2*w*(a+x*w)*(y-x)+(a^2+b^2)*(y-x)^2
  rw [← hx]
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (y-x))]

theorem sc_reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p q : ℝ) :
    (p/y-q)^2 = (p/x-q)^2 - (2*p*(p/x-q)/x^2)*(y-x) +
      (p^2*(2/(x^3*y)+1/(x^2*y^2)) - 2*p*q/(x^2*y))*(y-x)^2 := by
  field_simp
  ring

theorem sc_linear (a b x y : ℝ) :
    (a+b*y)^2 = (a+b*x)^2 + (2*b*(a+b*x))*(y-x) + b^2*(y-x)^2 := by ring

/-- Endpoint sampling at a fixed nuisance parameter does not require the
    optimized envelope to have a derivative. -/
theorem sc_endpoints {l x r C p f L R : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hc : 0 ≤ C)
    (hL : L ≤ f+p*(l-x)+C*(l-x)^2)
    (hR : R ≤ f+p*(r-x)+C*(r-x)^2) :
    min L R ≤ f+C*(r-l)^2/4 := by
  rcases eq_or_lt_of_le (hl.trans hr) with e|e
  · have h : l=x := by linarith
    subst l
    subst r
    apply le_trans (min_le_left _ _)
    simpa using hL
  have hp : 0 < r-l := by linarith
  have hu : (r-l)*min L R ≤ (r-l)*(f+C*(x-l)*(r-x)) := by
    linarith [mul_le_mul_of_nonneg_left ((min_le_left L R).trans hL) (sub_nonneg.mpr hr),
      mul_le_mul_of_nonneg_left ((min_le_right L R).trans hR) (sub_nonneg.mpr hl)]
  have k := (mul_le_mul_iff_right₀ hp).mp hu
  linarith [mul_nonneg hc (sq_nonneg (r+l-2*x))]

theorem sc_after_hide {f L R A B C p x l r : ℝ}
    (hl : l ≤ x) (hr : x ≤ r) (hc : 0 ≤ C)
    (hL : L ≤ f+p*(l-x)+C*(l-x)^2)
    (hR : R ≤ f+p*(r-x)+C*(r-x)^2) (ha : A ≤ L) (hb : B ≤ R) :
    min A B ≤ f+C*(r-l)^2/4 :=
  (min_le_min ha hb).trans (sc_endpoints hl hr hc hL hR)

end ObsGeom
