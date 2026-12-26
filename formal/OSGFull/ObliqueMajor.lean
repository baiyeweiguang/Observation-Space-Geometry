import OSGFull.ObliqueCurve
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique
variable {s : Scene} {Y σ D : ℝ}
theorem ray_size (h : Valid s Y σ) : len s.P ≤ 1+Y := by
  have ha := triangle s.n (s.n-s.P)
  rw [sub_sub_cancel,show len s.n = 1 by simp [len,h.hn],
    show len (s.n-s.P) = len (s.P-s.n) by rw [← neg_sub,show ∀ u : V3, len (-u) = len u from fun u => by simp [len,neg_dotProduct,dotProduct_neg]]] at ha
  exact ha.trans (add_le_add_right h.hP 1)

theorem transverse_bound (h : Valid s Y σ) (w : V3) :
    |(s.n ⨯₃ s.m) ⬝ᵥ w| ≤ len w := by
  let u := s.n ⨯₃ s.m
  have hl : len u ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    unfold u
    rw [cross_dot_cross,h.hn,h.hm,dotProduct_comm s.m s.n]
    exact ⟨zero_le_one,by nlinarith [sq_nonneg (s.n ⬝ᵥ s.m)]⟩
  have hc : len u * len w ≤ len w := mul_le_of_le_one_left (Real.sqrt_nonneg _) hl
  have h1 : -(u ⬝ᵥ w) ≤ len u * len w := by
    simpa [len,neg_dotProduct,dotProduct_neg] using holder (-u) w
  exact abs_le.mpr ⟨neg_le.mp (h1.trans hc), (holder _ _).trans hc⟩

theorem coeff (h : Valid s Y σ) :
    |x s| ≤ 1 ∧ |y s| ≤ 1 ∧ |v s| ≤ 1 ∧ |b s| ≤ 1+Y ∧ |c s| ≤ 1+Y ∧ |e s| ≤ 1+Y := by
  have ht : len s.T = 1 := by simp [len,h.ht]
  exact ⟨(unit_bound _ _ h.hn).trans ht.le,(unit_bound _ _ h.hm).trans ht.le,
    (transverse_bound h _).trans ht.le,(unit_bound _ _ h.hm).trans (ray_size h),
    (transverse_bound h _).trans (ray_size h),(transverse_bound h _).trans (ray_size h.swap)⟩

theorem offset_bound {L x a A B : ℝ} (hL : |L| ≤ A) (hx : |x| ≤ 1) (ha : |a| ≤ B) :
    |L*x+a| ≤ A+B := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ha)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg L) hx).trans hL

theorem main_curve (h : Valid s Y σ) (hd : large Y σ D) {L : ℝ} (hl : L ∈ Icc 0 (2*D)) :
    curved (Icc (r₀ D) 1) (Cstar Y σ D) (fun r => ordinary s (r,L)) := by
  obtain ⟨_,hy,hv,hb,hc,he⟩ := coeff h
  have hl' : |L| ≤ 2*D := by rw [abs_of_nonneg hl.1]; exact hl.2
  have hl'' : |L| ≤ 4*D := by linarith [hd.pos]
  have h₁ := linear_curve (I := Icc (r₀ D) 1) (L*x s+a s) (-1)
    (show |(-1:ℝ)| ≤ 4*D^2+1 by norm_num;nlinarith [sq_nonneg D])
  have h₂ := reciprocal_curve hd.size.1 (offset_bound hl' hy (show |(1:ℝ)| ≤ 1 by simp)) hb
  have h₃ := rational_curve (I := Icc (r₀ D) 1) _ (-c s) (offset_bound hl'' hv he)
    (show |-c s| ≤ 4*D^2+(1+Y) by rw [abs_neg];nlinarith [sq_nonneg D])
  have hg := scaled_curve h hd ((h₁.add h₃).add h₂)
  convert hg using 1
  funext r
  unfold ordinary rcLoss scNorm
  dsimp only
  ring

theorem near_repr (s : Scene) (hy : y s < 0) (r t : ℝ) :
    near s (r,t) =
     (((-1/y s*x s+a s)+(t/y s*x s-1)*r)^2 +
      scNorm (-1/y s*v s+e s) (t/y s*v s-c s) r + (t-b s)^2)/H s := by
  have he : 0 < 1+r^2 := by positivity
  unfold near rcSmall scNorm
  dsimp only
  have hny := hy.ne
  by_cases h : H s = 0
  · simp [h]
  field_simp
  ring

theorem small_curve (h : Valid s Y σ) (hd : large Y σ D) (hg : active s D)
    {t : ℝ} (ht : t ∈ Icc (-D) D) :
    curved (Icc 0 (r₀ D)) (Cstar Y σ D) (fun r => near s (r,t)) := by
  obtain ⟨hx,_,hv,_,hc,he⟩ := coeff h
  have hp := hd.pos
  have hy := negative hd hg
  have h₀ : |(-1)/y s| ≤ 4*D := by
    rw [abs_div,abs_neg,abs_one,abs_of_neg hy,div_le_iff₀ (by linarith : 0 < -y s)]
    have q : 1/(4*D) ≤ -y s := by unfold active at hg;linarith
    linarith [(div_le_iff₀ (show 0 < 4*D by positivity)).mp q]
  have h₁ : |t/y s| ≤ 4*D^2 := by
    rw [show t/y s=(-t)*(-1/y s) by ring,abs_mul,abs_neg,show 4*D^2=D*(4*D) by ring]
    exact mul_le_mul (abs_le.mpr ht) h₀ (abs_nonneg _) hp.le
  have hA := linear_curve (I := Icc 0 (r₀ D)) (-1/y s*x s+a s) (t/y s*x s-1)
    (by simpa only [sub_eq_add_neg] using offset_bound h₁ hx (show |(-1:ℝ)| ≤ 1 by simp) :
      |t/y s*x s-1| ≤ 4*D^2+1)
  have hB := rational_curve (I := Icc 0 (r₀ D)) _ (t/y s*v s-c s) (offset_bound h₀ hv he)
    (by rw [sub_eq_add_neg];exact offset_bound h₁ hv (by rw [abs_neg];exact hc) :
      |t/y s*v s-c s| ≤ 4*D^2+(1+Y))
  have hC : curved (Icc 0 (r₀ D)) 0 (fun _ => (t-b s)^2) :=
    fun _ _ => ⟨0,fun _ _ => by simp⟩
  have hD := scaled_curve h hd (((hA.add hB).add hC).weaken (by rw [add_zero];exact (maj_pos h hd).2.1))
  convert hD using 1
  exact funext fun r => near_repr s hy r t
end OSG.Oblique
