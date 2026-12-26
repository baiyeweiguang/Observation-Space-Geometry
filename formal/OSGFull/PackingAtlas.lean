import OSGFull.PackingMean
import OSGFull.PackingSelection
open Set
noncomputable section
namespace OSG.Packing
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem family (f : A × Vec → ℝ) (T : Set A) (hc : IsCompact T)
    (hf : ∀ a ∈ T, ∀ x ∈ cube, ContDiffAt ℝ 2 f (a,x)) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (W Tag I : Type) [Fintype Tag] [Fintype I] [Nonempty I]
      (tag : W → Tag) (x : W → Vec) (Q : W → ℝ) (choices : Tag → I → Set A)
      (q ε : ℝ), 0 < q → 0 < ε → ε ≤ 1 → (∀ z, q ≤ Q z) → (∀ z, x z ∈ cube) →
      (∀ t i, (choices t i).Nonempty ∧ IsCompact (choices t i) ∧ choices t i ⊆ T) →
      ∃ R : Set W, ∃ a : W → I → A, R.Finite ∧
        (R.ncard : ℝ) ≤ (Fintype.card Tag : ℝ) * (B/Real.sqrt (q/5)+1)^5/(Real.sqrt ε)^5 ∧
        (∀ z i, a z i ∈ choices (tag z) i) ∧
        ∀ z, let best := component f (a z) (x z) / Q z
             IsLeast ((fun b => component f b (x z)/Q z) '' {b | ∀ i, b i ∈ choices (tag z) i}) best ∧
             ∃ v, IsLeast ((fun w => component f (a w) (x z)/Q z) '' {w ∈ R | tag z = tag w}) v ∧
                0 ≤ v-best ∧ v-best ≤ ε := by
  obtain ⟨G,C,hG,hC,hj⟩ := joint f T hc hf
  let B := 1+2*C+G
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun W Tag I _ _ _ tag x Q choices q ε hq he he' hQ hx hch => ?_⟩
  have mw (z : W) (i : I) : ∃ a ∈ choices (tag z) i,
      ∀ b ∈ choices (tag z) i, f (a,x z) ≤ f (b,x z) := by
    obtain ⟨hn,hk,hs⟩ := hch (tag z) i
    have h : ContinuousOn (fun b => f (b,x z)) (choices (tag z) i) :=
      fun b hb => ((hf _ (hs hb) _ (hx z)).continuousAt.comp (f := fun u => (u,x z))
        (by fun_prop)).continuousWithinAt
    obtain ⟨u,hu,hm⟩ := hk.exists_isMinOn hn h
    exact ⟨u,hu,fun b hb => hm hb⟩
  choose a ha using mw
  have hv (z : W) := hj I (a z) (fun i => (hch _ _).2.2 ((ha z i).1)) (x z) (hx z)
  have hmin (z : W) (b : I → A) (hb : ∀ i, b i ∈ choices (tag z) i) :
      component f (a z) (x z) ≤ component f b (x z) :=
    mean_mono (fun i => (ha z i).2 _ (hb i))
  obtain ⟨R,hr,hn,hs⟩ := select tag x (fun z => averageSlope f (a z) (x z))
      (fun z => component f (a z)) Q hq he hG hC hQ hx (fun z => (hv z).1)
      (fun w z h => hmin z (a w) (fun i => by rw [h];exact (ha w i).1))
      (fun w z => (hv w).2 _ (hx z))
  refine ⟨R,a,hr,?_,fun z i => (ha z i).1,fun z => ⟨?_,hs z⟩⟩
  · have h : (R.ncard : ℝ) ≤ (Fintype.card Tag : ℝ) * (count B q ε : ℝ)^5 := by
      exact_mod_cast hn
    exact h.trans ((mul_le_mul_of_nonneg_left (bound_count hB hq he he') (Nat.cast_nonneg _)).trans_eq
      (by ring))
  · refine ⟨⟨a z,fun i => (ha z i).1,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact div_le_div_of_nonneg_right (hmin z b hb) (hq.trans_le (hQ z)).le
end OSG.Packing
