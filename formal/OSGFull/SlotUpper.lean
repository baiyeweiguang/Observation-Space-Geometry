import OSGFull.SlotSaddle
open Set Filter OSG.Train OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.Slot
variable {I : Type} [Fintype I]
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {S : Boxes I} {L : I → Camera × Z → ℝ} {W : Set Z}
  {F : Pose I → ℝ} {z : Pose I → Z}

/-- Every collection of sufficiently large camera curvatures works.
The slope neighborhood may depend on these curvatures. On every smaller
product window the dual has an exact smooth shared-point model. -/
theorem upper (hs : Windows S) (h₀ : box S ∈ 𝓝 0) (hl : Latent F S W L)
    (hz : W ∈ 𝓝 (z 0)) (hf : Smooth F 0) (h₂ : ∀ x ∈ box S, ContDiffAt ℝ 2 F x)
    (hm : IsLocalMin F 0) (he : ∀ i, Smooth (L i) (0,z 0)) (hc : ContinuousAt z 0)
    (ha : ∀ᶠ y in 𝓝 0, F y = ∑ i, L i (y i,z y)) :
    ∃ C : ℝ, 0<C ∧ ∀ A : I → ℝ, (∀ i,C ≤ A i) →
      Smooth (dual F S A) 0 ∧ (∃ x, Response F A S x) ∧
      (∀ p, Positive (penalty A p-F) (box S)) ∧
      ∃ U ∈ 𝓝 (0:Pose I), ∃ D : Set Z, ∀ T : Boxes I, Windows T → box T ⊆ U →
        (∀ p ∈ box T, ContDiffAt ℝ 2 (dual F S A) p) ∧ Latent (dual F S A) T D (beta L S A) := by
  let J := fun b : Pose I × Z => F b.1
  have hj : Smooth J (0,z 0) :=
    Smooth.comp (f := Prod.fst) (a := ((0 : Pose I),z 0)) hf
      (Eventually.of_forall fun _ => contDiffAt_fst)
  have hj₂ : ∀ b ∈ box S ×ˢ W, ContDiffAt ℝ 2 J b :=
    fun b hb => (h₂ _ hb.1).comp b contDiffAt_fst
  obtain ⟨C,hC,hc'⟩ := uniform J hs hl.compact hj₂
  obtain ⟨B,hB,hb⟩ := uniform (total L) hs hl.compact (total_two hl)
  refine ⟨max C B,hC.trans_le (le_max_left _ _),fun A hA => ?_⟩
  have hp := hc' A (fun i => (le_max_left C B).trans (hA i))
  have hp' := hb A (fun i => (le_max_right C B).trans (hA i))
  have ho : IsLocalMin (fun y => total L (y,z 0)) 0 := by
    filter_upwards [hm,h₀] with y hy hy'
    exact ha.self_of_nhds.ge.trans (hy.trans (hl.major y hy' _ (mem_of_mem_nhds hz)))
  obtain ⟨u,hu⟩ := peak hs h₀ hz hj hm hp
  obtain ⟨g,hg⟩ := peak hs h₀ hz (total_smooth he) ho hp'
  have hx : Response F A S (fun p => u (p,z 0)) := response hu
  have hd := dual_smooth hf hx
  obtain ⟨U,hU,D,hD⟩ := dual_latent hs hl hz hf he hc rfl ha hx hg hp'
  refine ⟨hd,⟨_,hx⟩,fun p => hp p _ (mem_of_mem_nhds hz),
    U ∩ {p | ContDiffAt ℝ ∞ (dual F S A) p},inter_mem hU hd,D,?_⟩
  intro T ht ht'
  exact ⟨fun p h => (show ContDiffAt ℝ ∞ (dual F S A) p from (ht' h).2).of_le two_le,hD T ht (ht'.trans inter_subset_left)⟩

end OSG.Slot
