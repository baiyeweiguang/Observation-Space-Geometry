import OSGFull.ChainPolyJet
open Filter Asymptotics MvPolynomial
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {ι : Type}

def algebra (K : Set (V ι)) : Subalgebra ℝ (ContinuousMap K ℝ) where
  carrier := {g | ∃ p : Poly ι, ∀ x : K, eval x.val p = g x}
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by rw [map_add,hp,hq]; rfl⟩
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun x => by rw [map_mul,hp,hq]; rfl⟩
  algebraMap_mem' r := ⟨C r, fun _ => eval_C _⟩

theorem separates (K : Set (V ι)) : (algebra K).SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun e => h (Subtype.ext e))
  let g : ContinuousMap K ℝ := ⟨fun t => t.val i, (continuous_apply i).comp continuous_subtype_val⟩
  have hg : g ∈ algebra K := ⟨X i,fun _ => eval_X _⟩
  exact ⟨_,⟨g,hg,rfl⟩,hi⟩

theorem approximate (K : Set (V ι)) (hK : IsCompact K) (f : V ι → ℝ) (hf : ContinuousOn f K)
    (ε : ℝ) (he : 0 < ε) : ∃ p : Poly ι, ∀ x ∈ K, |eval x p - f x| < ε := by
  letI := isCompact_iff_compactSpace.mp hK
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (algebra K) (separates K) (K.restrict f) (continuousOn_iff_continuous_restrict.mp hf) ε he
  obtain ⟨p,hp⟩ := g.property
  refine ⟨p,fun x hx => ?_⟩
  have hh := hg ⟨x,hx⟩
  rw [← hp,Real.norm_eq_abs] at hh
  exact hh

variable [Fintype ι]
def quotient (f : V ι → ℝ) (a x : V ι) := (f x - jet f a x) / rad a x

theorem radius_pos {a x : V ι} (h : x ≠ a) : 0 < rad a x :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))) (norm_radius a x)

theorem quotient_continuous (K : Set (V ι)) (f : V ι → ℝ) (a : V ι)
    (hf : ContinuousOn f K) (h : ContDiffAt ℝ 2 f a) : ContinuousOn (quotient f a) K := by
  intro x hx
  by_cases ha : x = a
  · subst x
    have ho : (fun y => ‖y-a‖^2) =O[𝓝 a] rad a := by
      apply isBigO_of_le
      intro y
      rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (radius_nonneg _ _)]
      exact norm_radius a y
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,show quotient f a a = 0 by simp [quotient,jet_at]]
    exact ((taylor f a h).trans_isBigO ho).tendsto_div_nhds_zero
  have hj : Continuous (jet f a) := continuous_iff_continuousAt.mpr fun y => (jet_derivative f a h y).continuousAt
  have hr : Continuous (rad a) := by unfold rad; fun_prop
  exact ((hf x hx).sub hj.continuousWithinAt).div hr.continuousWithinAt (radius_pos ha).ne'

theorem weighted (K : Set (V ι)) (hK : IsCompact K) (f : V ι → ℝ) (a : V ι)
    (hf : ContinuousOn f K) (h : ContDiffAt ℝ 2 f a) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Poly ι, ∀ x ∈ K, |eval x p - f x| ≤ ε * rad a x := by
  classical
  obtain ⟨p,hp⟩ := approximate K hK _ (quotient_continuous K f a hf h) ε he
  refine ⟨jetPoly f a + p * radiusPoly a,fun x hx => ?_⟩
  rw [map_add,map_mul,jet_eval,radius_eval]
  by_cases ha : x = a
  · subst x; simp [rad,jet_at]
  have hq : quotient f a x * rad a x = f x - jet f a x :=
    div_mul_cancel₀ _ (radius_pos ha).ne'
  rw [show jet f a x + eval x p * rad a x - f x =
    (eval x p - quotient f a x) * rad a x by rw [sub_mul,hq]; ring,
    abs_mul,abs_of_pos (radius_pos ha)]
  exact mul_le_mul_of_nonneg_right (hp x hx).le (radius_nonneg _ _)

end OSG.ChainPoly
