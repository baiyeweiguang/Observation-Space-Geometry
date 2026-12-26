import OSGFull.PackingRegions
import OSGFull.PackingAtlas
open Set OSG.Oblique
noncomputable section
namespace OSG.Packing
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem joint_selection (f : A × Vec → ℝ) (T : Set A) (hc : IsCompact T)
    (hf : ∀ a ∈ T, ∀ x ∈ cube, ContDiffAt ℝ 2 f (a,x))
    (Y σ D : ℝ) (hd : large Y σ D) (hs : 0 < σ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (W I : Type) [Fintype I] [Nonempty I]
      (scene : W → Scene) (rot : W → Fin 4 → ℝ) (choices : Atlas → I → Set A) (ε : ℝ),
      0 < ε → ε ≤ 1 → (∀ w, Valid (scene w) Y σ) → (∀ w, normSq (rot w) = 1) →
      (∀ t i, (choices t i).Nonempty ∧ IsCompact (choices t i) ∧ choices t i ⊆ T) →
      ∃ tag : W → Atlas, ∃ z : W → Vec, ∃ R : Set W, ∃ a : W → I → A,
        R.Finite ∧ (R.ncard : ℝ) ≤ L / (Real.sqrt ε)^5 ∧
        (∀ w, z w ∈ cube ∧ atT (tag w) (z w) = (scene w).T ∧ atQ (tag w) (z w) = rot w ∧
          ((tag w).2.2.1 = true ↔ active (scene w) D) ∧
          ((tag w).2.2.2 = true ↔ active (Oblique.flip (scene w)) D)) ∧
        (∀ w i, a w i ∈ choices (tag w) i) ∧
        ∀ w, let Q := denominator (scene w) D
             let value := fun b => component f b (z w) / Q
             IsLeast (value '' {b | ∀ i, b i ∈ choices (tag w) i}) (value (a w)) ∧
             ∃ v, IsLeast ((value ∘ a) '' {u ∈ R | tag w = tag u}) v ∧
                0 ≤ v-value (a w) ∧ v-value (a w) ≤ ε := by
  obtain ⟨B,hB,h⟩ := family f T hc hf
  have hD := hd.pos
  have hq : 0 < q₀ D σ := by unfold q₀; positivity
  let L := 192 * (B/Real.sqrt (q₀ D σ/5)+1)^5
  refine ⟨L,by unfold L;positivity,fun W I _ _ scene rot choices ε he he' hv hr ht => ?_⟩
  have hunit (w : W) : normSq (scene w).T = 1 := by
    simpa only [normSq,pow_two,dotProduct] using (hv w).ht
  have cover (w : W) := split_domain (hv w) hd _ _ (hunit w) (hr w)
  choose tag z hz using cover
  obtain ⟨R,a,hR,hn,ha,hm⟩ := h W Atlas I tag z (fun w => denominator (scene w) D)
    choices _ _ hq he he' (fun w => (positive_denominator (hv w) hd).2)
    (fun w => (hz w).1) ht
  refine ⟨tag,z,R,a,hR,?_,fun w => ?_,ha,hm⟩
  · rw [show Fintype.card Atlas = 192 by simp [Atlas,Face]] at hn
    simpa only [L,Nat.cast_ofNat] using hn
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hz w
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
end OSG.Packing
