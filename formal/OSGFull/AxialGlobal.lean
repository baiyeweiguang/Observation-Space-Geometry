import OSGFull.AxialResponse
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Axial

def good (p A a M : ℝ) (z : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ω (invDepth p A a) z ∧ ContDiffAt ℝ ω (profile p A a) z ∧
  invDepth p A a z ∈ Ioo (3/4) (9/4) ∧ profile p A a z < M ∧
  (0 ≤ z.2 → ∀ r : ℝ, profile p A a z ≤ surface p A a (z,r) ∧
    (profile p A a z = surface p A a (z,r) ↔ invDepth p A a z = r))

theorem outside (p A a t s r : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ha : 1 < a) (hb : a < 2) (hs : 0 ≤ s) (hr : r ∉ box) :
    A/16 ≤ loss p A a t s r := by
  have hg : (1/4:ℝ)^2 ≤ (r-a)^2 := by
    rw [box,mem_Icc] at hr
    rcases not_and_or.mp hr with h | h
    · rw [← neg_sq (r-a)]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [loss]
  linarith [mul_le_mul_of_nonneg_left hg hA.le,mul_nonneg hs (H_nonneg p a t r hp)]

theorem good_near (p A a M t : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ha : 1 < a) (hb : a < 2) (hM : 0 < M) : ∀ᶠ z in 𝓝 (t,0), good p A a M z := by
  obtain ⟨_,hi,hlocal⟩ := local_box p A a t hp hA ha hb
  have hv := profile_analytic p A a t hp hA ha hb
  have ht : profile p A a (t,0) < min M (A/16) := by
    rw [profile,value_zero p A a t hp hA ha hb]
    exact lt_min hM (by positivity)
  filter_upwards [hi.eventually (by simp),hv.eventually (by simp),hlocal,
    hv.continuousAt.eventually (gt_mem_nhds ht)] with z hc hd hu hz
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz
  refine ⟨hc,hd,hu.1,h₁,fun hs r => ?_⟩
  have he : invDepth p A a z = r → profile p A a z = surface p A a (z,r) := by
    intro h; rw [← h]; rfl
  by_cases hr : r ∈ box
  · have hm := (optimum_spec p A a z.1 z.2 hp hb).2
    refine ⟨hm hr,fun h => hu.2 r hr ?_,he⟩
    intro x hx
    exact h.ge.trans (hm hx)
  · have hl := lt_of_lt_of_le h₂ (outside p A a z.1 z.2 r hp hA ha hb hs hr)
    exact ⟨hl.le,fun h => False.elim (hl.ne h),he⟩

theorem uniform_good (p A a M : ℝ) (hp : 0 < p) (hA : 0 < A)
    (ha : 1 < a) (hb : a < 2) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ window, ∀ s : ℝ, |s| < ε → good p A a M (t,s) := by
  let U := interior {z | good p A a M z}
  have hsub : window ×ˢ {(0:ℝ)} ⊆ U := by
    rintro ⟨t,s⟩ ⟨_,hs⟩
    have he : s = 0 := hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (good_near p A a M t hp hA ha hb hM)
  obtain ⟨V,W,_,ho,hV,hW,h⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hsub
  obtain ⟨ε,hε,hb'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hW (mem_singleton _)))
  refine ⟨ε,hε,fun t ht s hs => ?_⟩
  have hws : s ∈ W := hb' (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  change (t,s) ∈ {z | good p A a M z}
  exact interior_subset (h (show (t,s) ∈ V ×ˢ W from ⟨hV ht,hws⟩))

end OSG.Axial
