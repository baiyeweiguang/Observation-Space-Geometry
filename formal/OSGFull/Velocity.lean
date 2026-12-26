import OSGFull.Minimum
import OSGFull.Fraction
open Matrix Filter Set
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
variable {f : X n → X m} {a : ℝ × X n}

def stationaryArc (f : X n → X m) (y v : X m) (x : ℝ → X n) (t : ℝ) : Prop :=
  ContDiffAt ℝ 4 f (x t) ∧ ContDiffAt ℝ 3 x t ∧
  (∀ᶠ u in 𝓝 t, G f y v (u,x u) = 0)

theorem arc_rate {y v : X m} {x : ℝ → X n} {t : ℝ}
    (h : stationaryArc f y v x t) :
    A f y v (t,x t) *ᵥ deriv x t = b f v (x t) ∧
    HasDerivAt (Path.finalLoss (f ∘ x) y v)
      (-((1-t)*(deriv x t ⬝ᵥ A f y v (t,x t) *ᵥ deriv x t))) t := by
  obtain ⟨hz,hJ⟩ := chains h.1 (h.2.1.differentiableAt (by norm_num)).hasDerivAt
  exact ⟨Path.velocity (fun u => J f (x u)) (f ∘ x) y v (K f (x t)) t
    (deriv x t) hz hJ h.2.2, Path.branch_rate (fun u => J f (x u)) (f ∘ x) y v (K f (x t))
    t (deriv x t) hz hJ h.2.2⟩

def LocalPositiveGraph (f : X n → X m) (y v : X m) (a : ℝ × X n) : Prop :=
  ∃ x : ℝ → X n, x a.1 = a.2 ∧
    (∀ᶠ p in 𝓝 a, G f y v p = 0 → x p.1 = p.2) ∧
    ∀ᶠ t in 𝓝 a.1, stationaryArc f y v x t ∧
      (∀ᶠ z in 𝓝 (x t), z ≠ x t → objective f y v t (x t) < objective f y v t z) ∧
      (let W := A f y v (t,x t)
       let c := b f v (x t)
       let d := deriv x t
       (∀ u, u ≠ 0 → 0 < u ⬝ᵥ W *ᵥ u) ∧
       W *ᵥ d = c ∧ d = W⁻¹ *ᵥ c ∧ d ⬝ᵥ W *ᵥ d = c ⬝ᵥ W⁻¹ *ᵥ c ∧
       HasDerivAt (Path.finalLoss (f ∘ x) y v) (-((1-t)*(c ⬝ᵥ W⁻¹ *ᵥ c))) t)

theorem positive_graph (y v : X m) (hf : ContDiffAt ℝ 4 f a.2) (hg : G f y v a = 0)
    (hp : (A f y v a).PosDef) : LocalPositiveGraph f y v a := by
  obtain ⟨x,hx,hc,hs,hu,_,_⟩ := regular hf y v hg hp
  refine ⟨x,hx,hu,?_⟩
  have he : Tendsto (fun t => (t,x t)) (𝓝 a.1) (𝓝 a) := by
    have e : ContinuousAt (fun t => (t,x t)) a.1 := continuousAt_id.prodMk hc.continuousAt
    simpa [ContinuousAt,hx] using e
  have hc' : Tendsto x (𝓝 a.1) (𝓝 a.2) := by simpa [ContinuousAt,hx] using hc.continuousAt
  filter_upwards [hc'.eventually (hf.eventually (by norm_num)),hc.eventually (by norm_num),
    hs.eventually_nhds,he.eventually (open_quadratic y v hf hp).eventually_nhds] with t ht hct hst htpos
  have h : stationaryArc f y v x t := ⟨ht,hct,hst⟩
  refine ⟨h,local_minimum (a := (t,x t)) y v ht hst.self_of_nhds htpos,?_⟩
  let W := A f y v (t,x t)
  let c := b f v (x t)
  have hp' := htpos.self_of_nhds
  have hi : IsUnit W := by
    apply mulVec_injective_iff_isUnit.mp
    intro u w hEq
    by_contra hne
    have hz := hp' (u-w) (sub_ne_zero.mpr hne)
    have heq : W *ᵥ (u-w) = 0 := by rw [mulVec_sub,hEq,sub_self]
    change 0 < (u-w) ⬝ᵥ W *ᵥ (u-w) at hz
    rw [heq,dotProduct_zero] at hz
    exact lt_irrefl _ hz
  obtain ⟨hd,hl⟩ := arc_rate h
  have heq : deriv x t = W⁻¹ *ᵥ c :=
    (invert_times _ hi _).symm.trans (congrArg (W⁻¹).mulVec hd)
  have hval : deriv x t ⬝ᵥ W *ᵥ deriv x t = c ⬝ᵥ W⁻¹ *ᵥ c := by
    rw [hd,← heq,dotProduct_comm]
  refine ⟨hp',hd,heq,hval,?_⟩
  rwa [← hval]

theorem initial_graph (x₀ : X n) (v : X m) (hf : ContDiffAt ℝ 4 f x₀)
    (hi : Function.Injective (J f x₀).mulVec) :
    LocalPositiveGraph f (f x₀) v (0,x₀) := by
  obtain ⟨hg,he⟩ := at_origin f x₀ v
  refine positive_graph _ _ hf hg ?_
  rw [he]
  classical
  simpa using (Matrix.PosDef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same hi

theorem monotone_branch {x : ℝ → X n} {y v : X m} {l r : ℝ} (hr : r ≤ 1)
    (h : ∀ t ∈ Icc l r, stationaryArc f y v x t ∧ (A f y v (t,x t)).PosDef) :
    AntitoneOn (Path.finalLoss (f ∘ x) y v) (Icc l r) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht => (arc_rate (h t ht).1).2.continuousAt.continuousWithinAt)
    (fun t ht => (arc_rate (h t (interior_subset ht)).1).2.hasDerivWithinAt) ?_
  intro t ht
  have ht' : t ∈ Icc l r := interior_subset ht
  exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (ht'.2.trans hr))
    (by simpa using (h t ht').2.posSemidef.dotProduct_mulVec_nonneg (deriv x t)))
end OSG.Flow
