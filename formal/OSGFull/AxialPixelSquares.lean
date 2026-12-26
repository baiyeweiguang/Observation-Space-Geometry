import OSGFull.AxialPixelView
open Finset
noncomputable section
namespace OSG.Axial
variable {p : ℕ}

def coeff (p d : ℝ) := p + 1/d^2
def vertical (p d b c : ℝ) := (p*d^2*b+d*c)/(1+p*d^2)
def bestV (p a t l r : ℝ) :=
  vertical p (1-t*r) (Real.sqrt l) (Real.sqrt l/(1-(1/8)*a))

theorem vertical_square (p d b c v : ℝ) (hp : 0 < p) (hd : 0 < d) :
    p*(v-b)^2 + (v/d-c)^2 =
    p*(b-d*c)^2/(1+p*d^2) + coeff p d*(v-vertical p d b c)^2 := by
  have hden : 0 < 1 + p*d^2 := by positivity
  unfold coeff vertical
  field_simp
  ring

theorem vertical_reduced (p a t l r : ℝ) (hb : a < 2) (hl : 0 ≤ l) :
    p*(Real.sqrt l-(1-t*r)*(Real.sqrt l/(1-(1/8)*a)))^2/(1+p*(1-t*r)^2) =
    l * H p a t r := by
  have hd : 0 < 1-(1/8:ℝ)*a := by linarith
  have he : Real.sqrt l-(1-t*r)*(Real.sqrt l/(1-(1/8)*a)) =
      Real.sqrt l*(t*r-(1/8)*a)/(1-(1/8)*a) := by
    rw [eq_div_iff hd.ne',sub_mul,mul_assoc (1-t*r),div_mul_cancel₀ _ hd.ne']
    ring
  rw [he,div_pow,mul_pow,Real.sq_sqrt hl,H]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem front_sum (s : Fin p → ℝ) (hs : ∑ i, s i = 0) (a t l r u v : ℝ) (hr : 0 < r) :
    ∑ i : Fin p, error s a t l (world r u v) (some i) =
      spread s*(r-a)^2 + p*(u^2+(v-Real.sqrt l)^2) := by
  have he (i : Fin p) : error s a t l (world r u v) (some i) =
      (s i)^2*(r-a)^2 - s i*(2*u*(r-a)) + (u^2+(v-Real.sqrt l)^2) := by
    rw [error,image_some _ _ _ _ _ hr]
    simp [obs]
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,hs,zero_mul,sub_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,spread]
  ring

theorem total_square (s : Fin p → ℝ) (hp : 2 ≤ p) (hs : ∑ i, s i = 0)
    (a t l r u v : ℝ) (hb : a < 2) (hl : 0 ≤ l) (hr : 0 < r) (hd : 0 < 1-t*r) :
    raw s a t l (world r u v) =
      loss p (spread s) a t l r + coeff p (1-t*r)*(u^2+(v-bestV p a t l r)^2) := by
  have hp' : (0:ℝ) < p := by positivity
  have hv := vertical_square p (1-t*r) (Real.sqrt l) (Real.sqrt l/(1-(1/8)*a)) v hp' hd
  rw [vertical_reduced _ _ _ _ _ hb hl] at hv
  have he : error s a t l (world r u v) none =
      (u/(1-t*r))^2 + (v/(1-t*r)-Real.sqrt l/(1-(1/8)*a))^2 := by
    rw [error,image_none _ _ _ _ _ hr];simp [obs]
  rw [raw,Fintype.sum_option,he,front_sum _ hs _ _ _ _ _ _ hr,div_pow,loss,bestV]
  unfold coeff at hv ⊢
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end OSG.Axial
