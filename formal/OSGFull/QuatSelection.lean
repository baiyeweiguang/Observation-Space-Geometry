import OSGFull.QuatJoint
open Matrix ObsGeom OSG.Packing OSG.Oblique Set
noncomputable section
namespace OSG.Quat

def branchValue (d : ℝ) (s : Rig) (c : Atlas) (f : Coef) :=
  (f ⬝ᵥ kernel c s) / denominator (obs s) d

set_option maxHeartbeats 1200000 in
theorem selection (n : V3) (Y σ d : ℝ) (hd : large Y σ d) (hs : 0 < σ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (U ι : Type) [Fintype ι] [Nonempty ι]
      (t : U → V3) (R : U → M3) (p : ι → Pair) (ε : ℝ),
      0 < ε → ε ≤ 1 → (∀ w, Proper (R w)) →
      (∀ w i, Valid (scene (rig n (t w) (R w)) (p i)) Y σ) →
      ∃ tag : U → Atlas, ∃ S : Set U, ∃ f : U → Coef, ∃ a : U → ι → Bank,
        S.Finite ∧ (S.ncard : ℝ) ≤ L / (Real.sqrt ε)^5 ∧
        ∀ w, let s := rig n (t w) (R w)
             let scoreAt := branchValue d s (tag w)
             matchTag s (tag w) d ∧ a w ∈ branches p d (tag w) ∧
             (∀ z, component (evaluate n) (a w) z =
               f w ⬝ᵥ kernel (tag w) (chart n (tag w) z)) ∧
             ∃ m : ι → ℝ, (∀ i, IsGLB (values (scene s (p i))) (m i)) ∧
               scoreAt (f w) = mean m ∧
               ∃ v, IsLeast ((scoreAt ∘ f) '' {u ∈ S | tag w = tag u}) v ∧
                 0 ≤ v - mean m ∧ v - mean m ≤ ε := by
  obtain ⟨L,hL,hl⟩ := joint_selection (evaluate n) (ambient Y d) (ambient_compact hd)
    (fun _ _ _ _ => (smooth_eval n).contDiffAt) Y σ d hd hs
  refine ⟨L,hL,fun U ι _ _ t R p ε he he' hr hv => ?_⟩
  cases isEmpty_or_nonempty U with
  | inl h =>
    exact ⟨isEmptyElim,∅,isEmptyElim,isEmptyElim,finite_empty,
      by simp only [ncard_empty,Nat.cast_zero];positivity,fun w => isEmptyElim w⟩
  | inr h =>
    let i₀ : ι := Classical.arbitrary ι
    let w₀ : U := Classical.choice h
    let s := fun w => rig n (t w) (R w)
    let V := fun w => scene (s w) (p i₀)
    choose q hq hR using fun w => cover (R w) (hr w)
    have ok (c : Atlas) (i : ι) : (choices d (p i) c).Nonempty ∧
        IsCompact (choices d (p i) c) ∧ choices d (p i) c ⊆ ambient Y d :=
      ⟨(choices_compact hd _ _).1,(choices_compact hd _ _).2,
       included n (t w₀) (R w₀) (hr w₀) (p i) c (hv w₀ i)⟩
    obtain ⟨tag,z,S,a,hS,hN,hz,ha,hm⟩ := hl U ι V q (fun c i => choices d (p i) c)
      ε he he' (fun w => hv w i₀) hq ok
    have hc (w : U) : chart n (tag w) (z w) = s w := by
      rw [chart,atR,(hz w).2.1,(hz w).2.2.1,hR w];rfl
    have ht (w : U) : matchTag (s w) (tag w) d := by
      refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
      · exact (hz w).2.2.2.1.trans ((truth (V w) d).1.symm)
      · exact (hz w).2.2.2.2.trans ((truth (Oblique.flip (V w)) d).1.symm)
    choose f hf using fun w => aggregate (d := d) (c := tag w) p (a w) (ha w)
    refine ⟨tag,S,f,a,hS,hN,fun w => ⟨ht w,ha w,(hf w).2 n,?_⟩⟩
    obtain ⟨m,hg,hmn⟩ := joint_exact hd p (hv w) (ht w) n (z w) (hc w)
    have eq (u : U) (hu : tag w = tag u) :
        jointScore n (s w) d (z w) (a u) = branchValue d (s w) (tag w) (f u) := by
      rw [jointScore,(hf u).2,← hu,hc w];rfl
    have hw : IsLeast (jointScore n (s w) d (z w) '' branches p d (tag w))
        (jointScore n (s w) d (z w) (a w)) := (hm w).1
    have win := hw.unique hmn
    refine ⟨m,hg,(eq w rfl).symm.trans win,?_⟩
    obtain ⟨v,hv',h₀,h₁⟩ := (hm w).2
    have him : (branchValue d (s w) (tag w) ∘ f) '' {u ∈ S | tag w = tag u} =
        (jointScore n (s w) d (z w) ∘ a) '' {u ∈ S | tag w = tag u} :=
      Set.EqOn.image_eq (fun u hu => (eq u hu.2).symm)
    refine ⟨v,?_,?_⟩
    · rw [him];exact hv'
    · rw [← win];exact ⟨h₀,h₁⟩
end OSG.Quat
