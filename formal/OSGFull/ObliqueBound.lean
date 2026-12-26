import OSGFull.Oblique
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique
variable {s : Scene} {Y σ D : ℝ}
def direction (s : Scene) := (1/(1+s.n ⬝ᵥ s.m)) • (s.n + s.m)

theorem escape (h : Valid s Y σ) :
    s.n ⬝ᵥ direction s = 1 ∧ (direction s - s.P) ⬝ᵥ (direction s - s.P) ≤ (Y+2/σ)^2 := by
  let k := s.n ⬝ᵥ s.m
  have hg : H s = 1-k*k := by
    unfold H area k
    rw [cross_dot_cross,h.hn,h.hm,one_mul,dotProduct_comm s.m s.n]
  have hn : 0 < 1+k := by
    have hp := h.posH
    rw [hg] at hp
    nlinarith [sq_nonneg (1+k)]
  have hs := h.pos
  have ha : s.n ⬝ᵥ direction s = 1 := by
    rw [direction,dotProduct_smul,smul_eq_mul,dotProduct_add,h.hn]
    exact one_div_mul_cancel hn.ne'
  have hb : direction s ⬝ᵥ direction s = 2/(1+k) := by
    rw [direction,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      add_dotProduct,dotProduct_add,dotProduct_add,h.hn,h.hm,dotProduct_comm s.m s.n]
    change 1/(1+k) * (1/(1+k) * (1+k+(k+1))) = 2/(1+k)
    field_simp
    ring
  have he : (direction s-s.n) ⬝ᵥ (direction s-s.n) * H s = (1-k)^2 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (direction s) s.n,
      hb,ha,h.hn,hg]
    field_simp
    ring
  have hu : len (direction s-s.n) ≤ 2/σ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity : 0 < σ^2)]
    apply le_trans (mul_le_mul_of_nonneg_left h.sep (sq_pos' _))
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ 1+k from hn.le)
      (show 0 ≤ 3-k by nlinarith [h.posH,hg,sq_nonneg (k-1)])]
  have hz := triangle (s.P-s.n) (direction s-s.n)
  rw [sub_sub_sub_cancel_right,show len (s.P-direction s)=len (direction s-s.P) by
    rw [← neg_sub,show ∀ u : V3, len (-u) = len u from fun u => by simp [len,neg_dotProduct,dotProduct_neg]]] at hz
  refine ⟨ha,?_⟩
  rw [← len_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hz.trans (add_le_add h.hP hu)) 2

theorem infinity_bound (h : Valid s Y σ) : ordinary s (1,0) ≤ M Y σ := by
  let U := direction s-s.P
  let V := direction s-s.Q
  have hf : feasible s.n s.m ((0:ℝ) • s.T - (1:ℝ) • s.P + s.Q) 1 U V := by
    have eq : direction (flip s) = direction s := by
      simp only [direction,flip,dotProduct_comm s.m s.n,add_comm s.m s.n]
    have hm := (escape h.swap).1
    rw [eq] at hm
    refine ⟨by rw [show U=direction s-s.P from rfl,dotProduct_sub,(escape h).1,h.hp,sub_self],
      by rw [show V=direction s-s.Q from rfl,dotProduct_sub,show s.m ⬝ᵥ direction s = 1 from hm,h.hq,sub_self],?_⟩
    simp only [U,V,one_smul,zero_smul]
    abel
  have hv := (escape h.swap).2
  rw [show direction (flip s)=direction s by
    simp only [direction,flip,dotProduct_comm s.m s.n,add_comm s.m s.n]] at hv
  have hc : energy U V ≤ M Y σ := by
    rw [M,two_mul]
    exact add_le_add (escape h).2 hv
  rw [ordinary_formula h 1 0 one_pos,div_le_iff₀ h.posH,mul_comm (M Y σ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc h.posH.le)
  rw [H,remainder _ _ _ _ _ _ h.hn h.hm one_pos hf]
  exact le_add_of_nonneg_right (by positivity)

def large (Y σ D : ℝ) := Real.sqrt (1+(Y+Real.sqrt (M Y σ+1))^2) ≤ D

theorem large.one (hd : large Y σ D) : 1 ≤ D :=
  (Real.le_sqrt zero_le_one (by positivity) |>.mpr (by nlinarith [sq_nonneg (Y+Real.sqrt (M Y σ+1))])).trans hd
theorem large.pos (hd : large Y σ D) : 0 < D := one_pos.trans_le hd.one
theorem large.size (hd : large Y σ D) : 0 < r₀ D ∧ r₀ D ≤ 1 := by
  have h := hd.pos
  exact ⟨by unfold r₀;positivity, (div_le_iff₀ (by positivity : 0 < 2*D)).mpr (by linarith [hd.one])⟩
theorem large.face (hd : large Y σ D) : ((1,0) : ℝ × ℝ) ∈ mainBox D :=
  ⟨⟨hd.size.2,le_rfl⟩,⟨le_rfl, by change (0:ℝ) ≤ 2*D;linarith [hd.pos]⟩⟩
end OSG.Oblique
