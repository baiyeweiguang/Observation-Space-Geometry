import OSGFull.WindowDepth
open Matrix ObsGeom OSG.Cloud OSG.Tracks
noncomputable section
namespace OSG.Window
def ratio (a : Cam) (p x : V3) := (atCam a p + a.R *ᵥ x) 2 / (atCam a p) 2
def pixel (B : ℝ) (a : Cam) (p x : V3) := v B (atCam a p) (atCam a p+a.R *ᵥ x)
def matrix (B : ℝ) (a : Cam) (p f : V3) (u ρ q : ℝ) :=
  lower (J B a p) (beta a p) f u ρ q
def normforce (B : ℝ) (a : Cam) (p f : V3) := (J B a p)⁻¹ᵀ *ᵥ f

theorem incidence_bound (B : ℝ) (a : Cam) (p f x : V3) (u ρ q : ℝ)
    (hb : 0 < B) (hz : 0 < atCam a p 2) (hu : 0 ≤ u) (hq : 0 < q)
    (hρ : 0 ≤ ρ) (hp : ρ < 1) (h : |ratio a p x - 1| ≤ ρ) :
    form (matrix B a p f u ρ q) x ≤ u * len (pixel B a p x)^2 +
      2*(normforce B a p f ⬝ᵥ pixel B a p x) - 2*(f ⬝ᵥ x) := by
  let r := ratio a p x
  have hr : 0 < r := by unfold r;linarith [(abs_le.mp h).1]
  have hnew : 0 < (atCam a p + a.R *ᵥ x) 2 := (div_pos_iff_of_pos_right hz).mp hr
  have he : J B a p *ᵥ x = r • pixel B a p x := by
    have hx := basis B _ _ hb hz hnew
    rw [add_sub_cancel_left,mulVec_mulVec,w,scale _ _ _ hb hz hnew,inv_div] at hx
    exact hx.symm
  have hv : normforce B a p f ⬝ᵥ pixel B a p x = r⁻¹ * (f ⬝ᵥ x) := by
    have hh : r * (normforce B a p f ⬝ᵥ pixel B a p x) = f ⬝ᵥ x := by
      rw [← smul_eq_mul,← dotProduct_smul,← he,dotProduct_mulVec,← mulVec_transpose,
        normforce,mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (jacobian _ _ _ hb hz),
        transpose_one,one_mulVec]
    rw [← hh,inv_mul_cancel_left₀ hr.ne']
  have hc : beta a p ⬝ᵥ x = 1-r := by
    rw [beta,smul_dotProduct,smul_eq_mul]
    unfold r ratio
    rw [Pi.add_apply]
    change _ = 1 - (_ + a.R 2 ⬝ᵥ x) / _
    field_simp
    ring
  refine (matrix_bound _ _ _ _ _ _ _ r hu hq hr hρ hp h).trans_eq ?_
  rw [hc,hv,he,square,square,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring
end OSG.Window
