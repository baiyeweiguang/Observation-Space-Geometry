import OSGFull.ObliqueMinimum
import ObsGeom.SpectrumSecant
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique

def curved (I : Set ℝ) (C : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ I, ∃ p : ℝ, ∀ y ∈ I, f y ≤ f x + p*(y-x)+C*(y-x)^2

variable {I : Set ℝ} {A B C : ℝ} {f g : ℝ → ℝ}

theorem curved.add (h : curved I A f) (k : curved I B g) :
    curved I (A+B) (fun r => f r + g r) := by
  intro u hu
  obtain ⟨p,hp⟩ := h u hu
  obtain ⟨q,hq⟩ := k u hu
  refine ⟨p+q,fun w hw => ?_⟩
  linarith [hp w hw,hq w hw]

theorem curved.weaken (h : curved I A f) (k : A ≤ B) : curved I B f := by
  intro u hu
  obtain ⟨p,hp⟩ := h u hu
  exact ⟨p,fun w hw => (hp w hw).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right k (sq_nonneg _)) _)⟩

theorem curved.scale (h : curved I C f) (ha : 0 < A) :
    curved I (C/A) (fun r => f r / A) := by
  intro u hu
  obtain ⟨p,hp⟩ := h u hu
  refine ⟨p/A,fun w hw => ?_⟩
  apply (div_le_div_of_nonneg_right (hp w hw) ha.le).trans_eq
  ring

theorem linear_curve (a b : ℝ) (k : |b| ≤ B) : curved I (B^2) (fun r => (a+b*r)^2) := by
  have h : b^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) k 2
  refine curved.weaken (A := b^2) ?_ h
  exact fun u _ => ⟨2*b*(a+b*u),fun w _ => (sc_linear a b u w).le⟩

theorem rational_curve (a b : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    curved I (A^2+B^2) (scNorm a b) := by
  have h : a^2+b^2 ≤ A^2+B^2 := by
    simpa using add_le_add (pow_le_pow_left₀ (abs_nonneg a) ha 2) (pow_le_pow_left₀ (abs_nonneg b) hb 2)
  refine curved.weaken (A := a^2+b^2) ?_ h
  exact fun u _ => ⟨_,fun w _ => sc_majorant a b u w⟩

def invCoeff (R P Q : ℝ) := 3*P^2/R^4+2*P*Q/R^3

theorem reciprocal_bound {R p q u w : ℝ} (hr : 0 < R)
    (hp : |p| ≤ A) (hq : |q| ≤ B) (hu : R ≤ u) (hw : R ≤ w) :
    p^2*(2/(u^3*w)+1/(u^2*w^2)) - 2*p*q/(u^2*w) ≤ invCoeff R A B := by
  have hu' := hr.trans_le hu
  have hw' := hr.trans_le hw
  have h1 : R^4 ≤ u^3*w := by
    rw [pow_succ];gcongr
  have h2 : R^4 ≤ u^2*w^2 := by
    rw [show R^4=R^2*R^2 by ring];gcongr
  have h3 : R^3 ≤ u^2*w := by
    rw [pow_succ];gcongr
  have hp' : p^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg p) hp 2
  have hm : p^2*(2/(u^3*w)+1/(u^2*w^2)) ≤ 3*A^2/R^4 := by
    rw [show 3*A^2/R^4=A^2*(2/R^4+1/R^4) by ring]
    gcongr
  have hah := (abs_nonneg p).trans hp
  have hg : -(2*p*q) ≤ 2*A*B := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  rw [sub_eq_add_neg,← neg_div]
  have ha := (abs_nonneg p).trans hp
  have hb := (abs_nonneg q).trans hq
  exact add_le_add hm ((div_le_div_of_nonneg_right hg (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h3))

theorem reciprocal_curve {R p q : ℝ} (hr : 0 < R) (hp : |p| ≤ A) (hq : |q| ≤ B) :
    curved (Icc R 1) (invCoeff R A B) (fun r => (p/r-q)^2) := by
  refine fun u hu => ⟨-(2*p*(p/u-q)/u^2),fun w hw => ?_⟩
  dsimp only
  rw [sc_reciprocal (hr.trans_le hu.1) (hr.trans_le hw.1),neg_mul,← sub_eq_add_neg]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (reciprocal_bound hr hp hq hu.1 hw.1)
    (sq_nonneg _)) _

def common (Y D : ℝ) := (4*D^2+1)^2 + ((4*D+(1+Y))^2+(4*D^2+(1+Y))^2)
def major (Y D : ℝ) := common Y D + invCoeff (r₀ D) (2*D+1) (1+Y)
def Cstar (Y σ D : ℝ) := major Y D / σ^2
variable {s : Scene} {Y σ D : ℝ}
theorem Valid.Ypos (h : Valid s Y σ) : 0 ≤ Y := (Real.sqrt_nonneg _).trans h.hP

theorem maj_pos (h : Valid s Y σ) (hd : large Y σ D) :
    0 ≤ common Y D ∧ common Y D ≤ major Y D ∧ 0 ≤ Cstar Y σ D := by
  have hy := h.Ypos
  have hr := hd.size.1
  have hp := hd.pos
  have hs := h.pos
  unfold Cstar major invCoeff common
  exact ⟨by positivity,le_add_of_nonneg_right (by positivity),by positivity⟩

theorem scaled_curve (h : Valid s Y σ) (hd : large Y σ D)
    (hf : curved I (major Y D) f) : curved I (Cstar Y σ D) (fun u => f u / H s) :=
  (hf.scale h.posH).weaken (div_le_div_of_nonneg_left
    ((maj_pos h hd).1.trans (maj_pos h hd).2.1) (pow_pos h.pos 2) h.sep)

end OSG.Oblique
