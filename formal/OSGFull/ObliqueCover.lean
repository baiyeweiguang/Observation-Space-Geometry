import OSGFull.ObliqueBound
open Matrix ObsGeom OSG.Rays OSG.Chord Set
noncomputable section
namespace OSG.Oblique
variable {s : Scene} {Y σ D : ℝ}

theorem small_parameter (h : Valid s Y σ) (hd : large Y σ D)
    (r L : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hl : 0 < L)
    (U V : V3) (hu : s.n ⬝ᵥ U = 0) (hv : s.m ⬝ᵥ V = 0)
    (he : r • (s.P+U) - (s.Q+V) = L • s.T) (hc : energy U V ≤ M Y σ+1) :
    ordinary s (r,L) ∈ charts s D := by
  have hU := ray_bound _ _ _ h.hn h.hp hu h.hP
    ((le_add_of_nonneg_right (sq_pos' V)).trans hc) hd
  have hV := ray_bound _ _ _ h.hm h.hq hv h.hQ
    ((le_add_of_nonneg_left (sq_pos' U)).trans hc) hd
  have hL : L ≤ 2*D := by
    have ha := triangle (r • (s.P+U)) (s.Q+V)
    rw [he,scale_len L hl.le,scale_len r hr.le,
        show len s.T = 1 by simp [len,h.ht],mul_one] at ha
    rw [two_mul]
    exact ha.trans (add_le_add ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hr').trans hU) hV)
  rcases le_total (r₀ D) r with h₀|h₀
  · exact Or.inl ⟨(r,L),⟨⟨h₀,hr'⟩,hl.le,hL⟩,rfl⟩
  let t := s.m ⬝ᵥ (s.P+U)
  have ht : -D ≤ t ∧ t ≤ D := abs_le.mp ((unit_bound _ _ h.hm).trans hU)
  have hy : 1+L*y s = r*t := by
    have hp := congrArg (fun z => s.m ⬝ᵥ z) he
    dsimp only at hp
    rw [dotProduct_sub,dotProduct_smul,dotProduct_add s.m s.Q,h.hq,hv,dotProduct_smul,
      smul_eq_mul,smul_eq_mul] at hp
    unfold y t
    linarith
  have hg := rc_guard hd.pos hr.le h₀ ht.2 hl hL hy
  have hd' := hd.pos
  have hn : y s < 0 := hg.trans_lt (by exact neg_neg_of_pos (by positivity))
  exact Or.inr ⟨hg,(r,t),⟨⟨hr.le,h₀⟩,ht⟩,by rw [overlap s hr hn,rc_inverse hn hy]⟩

theorem covered (h : Valid s Y σ) (hd : large Y σ D)
    (z w : ℝ) (hz : 0 < z) (hw : 0 < w) (hle : z ≤ w)
    (U V : V3) (hu : s.n ⬝ᵥ U = 0) (hv : s.m ⬝ᵥ V = 0)
    (he : z • (s.P+U) - w • (s.Q+V) = s.T) (hc : energy U V ≤ M Y σ+1) :
    ∃ d ∈ charts s D, d ≤ energy U V := by
  let r := z/w
  let L := 1/w
  have hr : 0 < r := div_pos hz hw
  have hL : 0 < L := by unfold L; positivity
  have hd' : r • (s.P+U) - (s.Q+V) = L • s.T := by
    rw [← he,smul_sub,smul_smul,smul_smul,show L*w=1 from one_div_mul_cancel hw.ne',
      one_smul,show L*z=r by unfold L r;ring]
  have hf : feasible s.n s.m (L • s.T-r • s.P+s.Q) r U V := by
    refine ⟨hu,hv,?_⟩
    rw [← hd',smul_add]
    abel
  refine ⟨_,small_parameter h hd r L hr ((div_le_one hw).mpr hle) hL U V hu hv hd' hc,?_⟩
  rw [ordinary_formula h _ _ hr,div_le_iff₀ h.posH,mul_comm (energy U V),H,
    remainder _ _ _ _ _ _ h.hn h.hm hr hf]
  exact le_add_of_nonneg_right (by positivity)

theorem cover (h : Valid s Y σ) (hd : large Y σ D) {d : ℝ} (hd' : d ∈ values s) :
    ∃ u ∈ charts s D ∪ charts (flip s) D, u ≤ d := by
  by_cases hp : d ≤ M Y σ + 1
  · obtain ⟨z,w,hz,hw,U,V,hu,hv,he,hc⟩ := hd'
    rcases le_total z w with hzw|hwz
    · obtain ⟨u,hu',hc'⟩ := covered h hd z w hz hw hzw U V hu hv he (hc.trans hp)
      exact ⟨u,Or.inl hu',hc'.trans hc⟩
    · have hr : w • ((flip s).P+V)-z • ((flip s).Q+U) = (flip s).T := by
        simp only [flip,← he,neg_sub]
      have heq : energy V U = energy U V := add_comm _ _
      obtain ⟨u,hu',hc'⟩ := covered h.swap hd w z hw hz hwz V U hv hu hr
        (heq.le.trans (hc.trans hp))
      exact ⟨u,Or.inr hu',hc'.trans (heq.le.trans hc)⟩
  · exact ⟨_,Or.inl (Or.inl ⟨(1,0),hd.face,rfl⟩),(infinity_bound h).trans (by linarith)⟩
end OSG.Oblique
