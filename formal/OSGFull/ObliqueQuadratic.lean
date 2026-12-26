import OSGFull.ObliqueMajor
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique

def positiveQuad (f : ℝ → ℝ) :=
  ∃ A B C : ℝ, 0 < A ∧ ∀ t, f t = A*t^2 - 2*B*t+C

def optimum (l u : ℝ) (f : ℝ → ℝ) :=
  min u (max l (((f (-1)-f 1)/4)/((f 1+f (-1)-2*f 0)/2)))

theorem clip {l u : ℝ} (hl : l ≤ u) (f : ℝ → ℝ) (h : positiveQuad f) :
    optimum l u f ∈ Icc l u ∧ ∀ t ∈ Icc l u, f (optimum l u f) ≤ f t := by
  obtain ⟨A,B,C,hA,hf⟩ := h
  have e : optimum l u f = min u (max l (B/A)) := by
    unfold optimum
    rw [hf,hf,hf]
    congr 3 <;> ring
  rw [e]
  refine ⟨⟨le_min hl (le_max_left _ _),min_le_left _ _⟩,fun t ht => ?_⟩
  have ha (z : ℝ) (hz : 0 ≤ (A*z-B)*(t-z)) : f z ≤ f t := by
    rw [hf,hf]
    nlinarith [mul_nonneg hA.le (sq_nonneg (t-z))]
  rcases le_total (B/A) l with he|he
  · rw [max_eq_left he,min_eq_right hl]
    exact ha _ (mul_nonneg (by linarith [(div_le_iff₀ hA).mp he]) (sub_nonneg.mpr ht.1))
  rw [max_eq_right he]
  rcases le_total (B/A) u with he'|he'
  · rw [min_eq_right he']
    exact ha _ (by rw [mul_div_cancel₀ _ hA.ne',sub_self,zero_mul])
  · rw [min_eq_left he']
    exact ha _ (mul_nonneg_of_nonpos_of_nonpos (by linarith [(le_div_iff₀ hA).mp he'])
      (sub_nonpos.mpr ht.2))

theorem quad3 (X Y Z A B C R H : ℝ) (h : 0 < X^2+Y^2+Z^2/R) (hH : 0 < H) :
    positiveQuad (fun t => ((X*t+A)^2+(Y*t+B)^2+(Z*t+C)^2/R)/H) := by
  refine ⟨_, -(X*A+Y*B+Z*C/R)/H,(A^2+B^2+C^2/R)/H,div_pos h hH,fun t => ?_⟩
  ring

variable {s : Scene} {Y σ D r : ℝ}
theorem main_quad (h : Valid s Y σ) (hr : 0 < r) :
    positiveQuad (fun L => ordinary s (r,L)) := by
  have hg : 0 < (x s)^2+(y s/r)^2+(v s)^2/(1+r^2) := by
    by_cases hx : x s = 0
    · by_cases hy : y s = 0
      · have e := transverse _ s.m _ h.hn (show s.n ⬝ᵥ s.T = 0 from hx)
        change H s * (s.T ⬝ᵥ s.T) = (y s)^2+(v s)^2 at e
        rw [h.ht,hy] at e
        have hH := h.posH
        have hv : 0 < (v s)^2 := by linarith
        exact add_pos_of_nonneg_of_pos (by positivity) (div_pos hv (by positivity))
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (div_ne_zero hy hr.ne'))) (by positivity)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
        (sq_nonneg _)) (by positivity)
  have e := quad3 _ _ _ (a s-r) (1/r-b s) (e s-r*c s) _ _ hg h.posH
  convert e using 1
  funext t
  simp only [ordinary,rcLoss]
  ring

theorem small_quad (h : Valid s Y σ) (hd : large Y σ D) (hg : active s D) (r : ℝ) :
    positiveQuad (fun t => near s (r,t)) := by
  have hp := negative hd hg
  have hz : 0 < (r*x s)^2+(y s)^2+(r*v s)^2/(1+r^2) :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hp)) (by positivity)
  have he := quad3 _ _ _ (-x s-y s*(r-a s)) (-y s*b s) (-v s-y s*(r*c s-e s))
    _ _ hz (mul_pos (sq_pos_of_neg hp) h.posH)
  convert he using 1
  funext t
  simp only [near,rcSmall]
  ring
end OSG.Oblique
