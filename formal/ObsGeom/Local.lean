import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace ObsGeom
open Filter Module LinearMap
open scoped Topology

section Chart
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A local image theorem. The two invertible derivatives are explicit hypotheses.
p is the chosen free coordinate, c the constraint, h the gauge-fixed imaging map.
It suffices that c vanishes on a neighborhood of the branch in parameter space. -/
theorem local_image (h : X → Y) (p : Y → X) (c : Y → Z) (a : X)
    (e : X ≃L[ℝ] X) (f : Y ≃L[ℝ] X × Z)
    (he : HasStrictFDerivAt (p ∘ h) (e : X →L[ℝ] X) a)
    (hf : HasStrictFDerivAt (fun y => (p y, c y)) (f : Y →L[ℝ] X × Z) (h a))
    (hh : ContinuousAt h a) (hp : ContinuousAt p (h a))
    (valid : ∀ᶠ x in 𝓝 a, c (h x) = 0) :
    ∃ S ∈ 𝓝 a, ∀ᶠ y in 𝓝 (h a), c y = 0 ↔ y ∈ h '' S := by
  let g := fun y => (p y, c y)
  let T := { y | hf.localInverse g f (h a) (g y) = y }
  have ht : T ∈ 𝓝 (h a) := hf.eventually_left_inverse
  let S := { x | c (h x) = 0 } ∩ h ⁻¹' T
  have hs : S ∈ 𝓝 a := inter_mem valid (hh.preimage_mem_nhds ht)
  have hi : (p ∘ h) '' S ∈ 𝓝 (p (h a)) := by
    have hm := Filter.image_mem_map (m := p ∘ h) hs
    rw [he.map_nhds_eq_of_equiv] at hm
    exact hm
  refine ⟨S, hs, ?_⟩
  filter_upwards [ht, hp.preimage_mem_nhds hi] with y hy hy'
  constructor
  · intro cy
    obtain ⟨x,hx,hpx⟩ := hy'
    refine ⟨x, hx, ?_⟩
    have heq : g (h x) = g y := Prod.ext hpx (hx.1.trans cy.symm)
    have hv : hf.localInverse g f (h a) (g (h x)) = h x := hx.2
    rw [heq] at hv
    exact hv.symm.trans hy
  · rintro ⟨x,hx,rfl⟩
    exact hx.1
end Chart

section Cycle
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Type*} [AddCommGroup W]

/-- In the linearized loop, after transport to a common frame, a missing edge
can absorb any residual. The construction works for vector-valued increments. -/
theorem close_missing (i : ι) (x : ι → W) :
    ∃ y : ι → W, (∑ j, y j) = 0 ∧ ∀ j, j ≠ i → y j = x j := by
  refine ⟨fun j => x j + if j = i then -(∑ k, x k) else 0, ?_, ?_⟩
  · simp [Finset.sum_add_distrib]
  · intro j h
    simp [h]

/-- A test ignoring even one edge is vacuous if it accepts all closed loops. -/
theorem local_test_trivial (i : ι) (P : (ι → W) → Prop)
    (locality : ∀ x y, (∀ j, j ≠ i → y j = x j) → P y → P x)
    (sound : ∀ x, (∑ j, x j) = 0 → P x) : ∀ x, P x := by
  intro x
  obtain ⟨y,h,e⟩ := close_missing i x
  exact locality x y e (sound y h)

variable [Module ℝ W] [FiniteDimensional ℝ W]
def loopSum (ι W : Type*) [Fintype ι] [AddCommGroup W] [Module ℝ W] :
    (ι → W) →ₗ[ℝ] W where
  toFun x := ∑ i, x i
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

/-- The loop sum has full rank. Apply at W = Fin 3 → ℝ. -/
theorem loop_rank (i : ι) (W : Type*) [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] :
    finrank ℝ (range (loopSum ι W)) = finrank ℝ W := by
  have ht : range (loopSum ι W) = ⊤ := by
    apply range_eq_top.mpr
    intro w
    refine ⟨fun j => if j = i then w else 0, ?_⟩
    simp [loopSum]
  rw [ht, finrank_top]
end Cycle
end ObsGeom
