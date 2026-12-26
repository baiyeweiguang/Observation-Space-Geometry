import OSGFull.ChainPolyTaylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
open Filter Asymptotics Metric
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem coercive (H : E →L[ℝ] E →L[ℝ] ℝ) (hp : ∀ v ≠ 0, 0 < H v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ H v v := by
  have unit (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hv : ∃ v : E, v ≠ 0
  · obtain ⟨v,hv⟩ := hv
    have hc : Continuous (fun x => H x x) := by fun_prop
    obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn ⟨_,unit v hv⟩ hc.continuousOn
    refine ⟨H u u,hp u ?_,fun x => ?_⟩
    · intro h; simp [h] at hu
    by_cases hx : x = 0
    · simp [hx]
    let y := ‖x‖⁻¹ • x
    have he : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
    calc
      H u u * ‖x‖^2 ≤ H y y * ‖x‖^2 :=
        mul_le_mul_of_nonneg_right (hm (unit x hx)) (sq_nonneg _)
      _ = H (‖x‖ • y) (‖x‖ • y) := by simp [map_smul];ring
      _ = H x x := by rw [he]
  · push_neg at hv
    exact ⟨1,one_pos,fun x => by rw [hv x];simp⟩

omit [ProperSpace E] [NormedSpace ℝ E] in
theorem globalization (K : Set E) (hK : IsCompact K) (f : E → ℝ) (a : E)
    (hc : ContinuousOn f K) (hm : ∀ x ∈ K, x ≠ a → f a < f x)
    (c : ℝ) (hc' : 0 < c) (hl : ∀ᶠ x in 𝓝 a, c * ‖x-a‖^2 ≤ f x - f a) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d * ‖x-a‖^2 ≤ f x - f a := by
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hl
  let S := K \ ball a r
  have hne (x) (hx : x ∈ S) : x ≠ a := fun h => hx.2 (h ▸ mem_ball_self hr)
  have hp (x) (hx : x ∈ S) : 0 < ‖x-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne x hx)))
  by_cases hn : S.Nonempty
  · let g := fun x => (f x - f a) / ‖x-a‖^2
    have hg : ContinuousOn g S :=
      ((hc.mono Set.diff_subset).sub continuousOn_const).div
        (by fun_prop) (fun x hx => (hp x hx).ne')
    obtain ⟨y,hy,hy'⟩ := (hK.diff isOpen_ball).exists_isMinOn hn hg
    have hypos : 0 < g y := div_pos (sub_pos.mpr (hm _ hy.1 (hne y hy))) (hp y hy)
    refine ⟨min c (g y),lt_min hc' hypos,fun x hx => ?_⟩
    by_cases he : x ∈ ball a r
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (hb x he)
    exact (le_div_iff₀ (hp x ⟨hx,he⟩)).mp ((min_le_right _ _).trans (hy' ⟨hx,he⟩))
  · exact ⟨c,hc',fun x hx => hb x (by by_contra h;exact hn ⟨x,hx,h⟩)⟩

theorem growth (K : Set E) (hK : IsCompact K) (f : E → ℝ) (a : E)
    (ha : K ∈ 𝓝 a) (hc : ContinuousOn f K) (hm : ∀ x ∈ K, x ≠ a → f a < f x)
    (hf : ContDiffAt ℝ 2 f a) (hp : ∀ v ≠ 0, 0 < second f a v v) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d * ‖x-a‖^2 ≤ f x - f a := by
  have hmin : IsLocalMin f a := by
    filter_upwards [ha] with x hx
    by_cases he : x = a
    · exact he ▸ le_rfl
    exact (hm x hx he).le
  obtain ⟨c,hc',hh⟩ := coercive _ hp
  have h4 : 0 < c / 4 := by positivity
  apply globalization K hK f a hc hm (c/4) h4
  filter_upwards [(isLittleO_iff.mp (taylor f a hf)) h4] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,jet,hmin.fderiv_eq_zero,
    ContinuousLinearMap.zero_apply] at hx
  linarith [(abs_le.mp hx).1,hh (x-a)]

end OSG.ChainPoly
