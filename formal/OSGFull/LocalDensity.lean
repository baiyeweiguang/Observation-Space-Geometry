import OSGFull.LocalAnalytic
open Matrix Module OSG.Four OSG.Border Filter ObsGeom Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.LocalFamily
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Each witness may be a different parameter. Intersection density is proved
    on the chart, never assumed for the collection of minors. -/
theorem generic_intersection {I : Type} [Fintype I] (f : I → X → ℝ) (U : Set X)
    (hc : IsPreconnected U) (ha : ∀ i, AnalyticOnNhd ℝ (f i) U)
    (hn : ∀ i, ∃ x ∈ U, f i x ≠ 0) (V : Set X)
    (ho : IsOpen V) (hs : V ⊆ U) (hv : V.Nonempty) :
    ∃ x ∈ V, ∀ᶠ y in 𝓝 x, ∀ i, f i y ≠ 0 := by
  classical
  have aux (s : Finset I) : ∃ x ∈ V, ∀ᶠ y in 𝓝 x, ∀ i ∈ s, f i y ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hv
      exact ⟨x,hx,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hx'⟩ := ih
      obtain ⟨W,hW,hw,hxw⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hx')
      have ex : ∃ a ∈ W, f i a ≠ 0 := by
        by_contra! h
        have he : f i =ᶠ[𝓝 x] 0 := by
          filter_upwards [hw.mem_nhds hxw] with z hz
          exact h z hz
        obtain ⟨a,ha',hne⟩ := hn i
        exact hne ((ha i).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hs hx) he ha')
      obtain ⟨a,ha',hne⟩ := ex
      refine ⟨a,(hW ha').1,?_⟩
      filter_upwards [hw.mem_nhds ha',(ha i a (hs (hW ha').1)).continuousAt.eventually_ne hne]
        with y hy hyi j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hyi
      · exact (hW hy).2 j hj
  simpa using aux Finset.univ

variable {A B : Type} [Fintype A] [Fintype B]
theorem analytic_samples : ContDiff ℝ ω (samples (A := A) (B := B)) := by
  refine contDiff_pi.mpr fun e => contDiff_pi.mpr fun i => ?_
  simp [samples,R,T,P,mulVec,dotProduct,Fin.sum_univ_three]
  fun_prop

def check (i : Cell A B ⊕ Row A B) (s : Model A B) : ℝ :=
  Sum.elim (fun g => checkDet g (samples s)) (fun r => checkArea r (samples s)) i

theorem analytic_check {s : Model A B} (hp : valid (samples s)) (i : Cell A B ⊕ Row A B) :
    AnalyticAt ℝ (check i) s := by
  cases i with
  | inl g => exact ((analytic_test hp g).contDiffAt.comp s analytic_samples.contDiffAt
      (n := ω)).analyticAt
  | inr r => exact ((analytic_area r).comp analytic_samples).contDiffAt.analyticAt

omit [Fintype A] [Fintype B] in
theorem checked {s : Model A B} (hp : valid (samples s)) (hc : calibrated s)
    (ht : ∀ i, check i s ≠ 0) :
    ∃ l, Tests (picture (samples s)) (cropAll (logZ (samples s))) l := by
  apply tests_of_minors _ (consistent hc hp) (fun g => ht (.inl g))
  intro r
  unfold regular off
  simp only [lift_sample hp]
  exact ht (.inr r)

variable [FiniteDimensional ℝ X]
theorem generic_family (s : X → Model A B) (U : Set X)
    (hu : IsOpen U) (hU : IsPreconnected U)
    (hs : AnalyticOnNhd ℝ s U) (hi : ∀ a ∈ U, Function.Injective (fderiv ℝ s a))
    (dim : finrank ℝ X + 7 = 6 * Fintype.card (Camera A) + 3 * Fintype.card (Point B))
    (hf : ∀ x ∈ U, fixed (s x) ∧ calibrated (s x) ∧ P (s x) (.inl 0) 2 = 1)
    (hp : ∀ x ∈ U, valid (samples (s x)))
    (hw : ∀ i, ∃ x ∈ U, check i (s x) ≠ 0)
    (V : Set X) (ho : IsOpen V) (hV : V ⊆ U) (hv : V.Nonempty) :
    let q := samples ∘ s
    let h := picture ∘ q
    ∃ x ∈ V, ∀ᶠ a in 𝓝 x, Function.Injective (fderiv ℝ h a) ∧
      ∃ c : Row A B → Pixel → ℝ, (∀ r, Eqn (h a) (cropAll (logZ (q a))) r (c r)) ∧
        ContDiffAt ℝ ∞ (equations c) (h a) ∧ Defines h a (equations c) := by
  have ha (i : Cell A B ⊕ Row A B) : AnalyticOnNhd ℝ (fun x => check i (s x)) U :=
    fun x hx => (((analytic_check (hp x hx) i).contDiffAt (n := ω)).comp x
      (hs x hx).contDiffAt).analyticAt
  obtain ⟨x,hx,ht⟩ := generic_intersection _ U hU ha hw V ho hV hv
  refine ⟨x,hx,?_⟩
  filter_upwards [hu.mem_nhds (hV hx),ht] with a h₁ h₂
  obtain ⟨l,hl⟩ := checked (hp a h₁) (hf a h₁).2.1 h₂
  apply branch s a l (hs a h₁).contDiffAt (hi a h₁) dim _ (hp a h₁) hl
  filter_upwards [hu.mem_nhds h₁] with t ht
  exact ⟨(hf t ht).1,(hf t ht).2.1,(hf t ht).2.2.trans (hf a h₁).2.2.symm⟩
end OSG.LocalFamily
