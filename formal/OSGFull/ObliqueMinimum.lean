import OSGFull.ObliqueCover
open Matrix ObsGeom OSG.Rays OSG.Chord Set Filter
open scoped Topology
noncomputable section
namespace OSG.Oblique
variable {s : Scene} {Y σ D : ℝ}
theorem ordinary_cont (h : Valid s Y σ) (q : ℝ × ℝ) (hq : 0 < q.1) :
    ContinuousAt (ordinary s) q := by
  have hH := h.posH
  have hi : 0 < 1 + q.1^2 := by positivity
  unfold ordinary rcLoss
  fun_prop (disch := first | exact hq.ne' | exact hi.ne' | exact hH.ne')

theorem near_cont (h : Valid s Y σ) (hy : y s < 0) (q : ℝ × ℝ) :
    ContinuousAt (near s) q := by
  have hH : 0 < y s ^2 * H s := mul_pos (sq_pos_of_neg hy) h.posH
  have hi : 0 < 1 + q.1^2 := by positivity
  unfold near rcSmall
  fun_prop (disch := first | exact hi.ne' | exact hH.ne')

theorem negative (hd : large Y σ D) (hg : active s D) : y s < 0 := by
  have h := hd.pos
  exact lt_of_le_of_lt hg (neg_neg_of_pos (by positivity))

theorem compact_charts (h : Valid s Y σ) (hd : large Y σ D) : IsCompact (charts s D) := by
  apply IsCompact.union
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (fun q hq => (ordinary_cont h q (hd.size.1.trans_le hq.1.1)).continuousWithinAt)
  · by_cases hg : active s D
    · simp only [hg,true_and,setOf_mem_eq]
      exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (fun q _ => (near_cont h (negative hd hg) q).continuousWithinAt)
    · simp [hg]

theorem flip_values (s : Scene) : values (flip s) = values s := by
  ext d
  constructor
  · rintro ⟨z,w,hz,hw,U,V,hu,hv,he,hc⟩
    refine ⟨w,z,hw,hz,V,U,hv,hu,?_,(add_comm _ _).le.trans hc⟩
    simp only [flip] at he
    rw [← neg_sub,he,neg_neg]
  · rintro ⟨z,w,hz,hw,U,V,hu,hv,he,hc⟩
    refine ⟨w,z,hw,hz,V,U,hv,hu,?_,(add_comm _ _).le.trans hc⟩
    simp only [flip,← he,neg_sub]

theorem faces (h : Valid s Y σ) (hd : large Y σ D)
    {z : ℝ} (hz : z ∈ lowerBounds (values s)) : z ∈ lowerBounds (charts s D) := by
  rintro _ (⟨⟨r,L⟩,⟨⟨hr,_⟩,hl,_⟩,rfl⟩|⟨hg,⟨r,t⟩,⟨⟨hr,hr'⟩,_,ht⟩,rfl⟩)
  · have hp : 0 < r := hd.size.1.trans_le hr
    have hc : ContinuousAt (fun u => ordinary s (r,u)) L :=
      (ordinary_cont h (r,L) hp).comp (f := fun u => (r,u)) (by fun_prop)
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi L))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hz (physical h hp (lt_of_le_of_lt hl hu))
  · have hy := negative hd hg
    have hc : ContinuousAt (fun u => near s (u,t)) r :=
      (near_cont h hy (r,t)).comp (f := fun u => (u,t)) (by fun_prop)
    rcases (show 0 ≤ r from hr).eq_or_lt with h0|hp
    · subst r
      apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds hd.size.1)] with u hu hu'
      have hu0 : 0 < u := hu
      rw [overlap s hu0 hy]
      exact hz (physical h hu0 (rc_chart_sign hd.pos hu0.le (le_of_lt hu') ht hy))
    · rw [overlap s hp hy]
      exact hz (physical h hp (rc_chart_sign hd.pos hp.le hr' ht hy))

theorem minimum (h : Valid s Y σ) (hd : large Y σ D) :
    ∃ m, IsLeast (charts s D ∪ charts (flip s) D) m ∧ IsGLB (values s) m := by
  have hc := (compact_charts h hd).union (compact_charts h.swap hd)
  obtain ⟨m,hm⟩ := hc.exists_isLeast ⟨_,Or.inl (Or.inl ⟨(1,0),hd.face,rfl⟩)⟩
  refine ⟨m,hm,fun d hmem => ?_,fun z hz => ?_⟩
  · obtain ⟨u,hu,he⟩ := cover h hd hmem
    exact (hm.2 hu).trans he
  · rcases hm.1 with h1|h2
    · exact faces h hd hz h1
    · exact faces h.swap hd (by rwa [flip_values]) h2
end OSG.Oblique
