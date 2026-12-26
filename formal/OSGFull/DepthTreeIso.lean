import OSGFull.DepthTreeLift
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree
variable {B I J E L K : Type} [CommRing B] [Algebra ℝ B]

theorem universal_lift [Fintype E] (N : Network I J E L K) (a : Data E L K B) (h : Valid N a) :
    ∃ f : LocalRing N →ₐ[ℝ] B, ∀ v, f (universal N v) = a v := by
  obtain ⟨f,hf⟩ := generic_lift h.extract_ok
  refine ⟨f,?_⟩
  have he : f ∘ universal N = a := by
    apply valid_ext ((universal_valid N).map f) h
    rw [map_extract,universal,(generic_ok N).extract_assemble,hf]
  exact congrFun he

theorem universal_unique (N : Network I J E L K) {f g : LocalRing N →ₐ[ℝ] B}
    (h : ∀ v, f (universal N v) = g (universal N v)) : f=g := by
  have he : f ∘ universal N = g ∘ universal N := funext h
  have hh := congrArg (extract N) he
  rw [map_extract,map_extract,universal,(generic_ok N).extract_assemble] at hh
  have hb : f.comp (includeBase N) = g.comp (includeBase N) := by
    apply extension_unique
    intro a
    cases a with
    | rot i r c => exact congrArg (fun z => z.R i r c) hh
    | cam i r => exact congrArg (fun z => z.C i r) hh
    | obj j r => exact congrArg (fun z => z.X j r) hh
  have hf : f.toRingHom = g.toRingHom :=
    DepthRing.ext (localCoord N) fun a => DFunLike.congr_fun hb a
  exact AlgHom.ext fun a => DFunLike.congr_fun hf a

variable [Fintype E]

/-- Both maps are defined on the original generators and are mutually
inverse there. In particular no radical or reduction is taken. -/
theorem local_iso (N : Network I J E L K) :
    ∃ f : QuotientRing N ≃ₐ[ℝ] LocalRing N, ∀ v, f (gens N v)=universal N v := by
  obtain ⟨f,hf⟩ := quotient_lift N _ (universal_valid N)
  obtain ⟨g,hg⟩ := universal_lift N _ (gens_valid N)
  have h₁ : f.comp g = AlgHom.id ℝ (LocalRing N) :=
    universal_unique N fun v => (congrArg f (hg v)).trans (hf v)
  have h₂ : g.comp f = AlgHom.id ℝ (QuotientRing N) :=
    quotient_unique N fun v => (congrArg g (hf v)).trans (hg v)
  exact ⟨AlgEquiv.ofAlgHom f g h₁ h₂,hf⟩

theorem localization (N : Network I J E L K) :
    ∃ f : QuotientRing N ≃+* Localization.Away (denom (localCoord N)),
      ∀ e, f (gens N (.inl (.inl e,.scale))) =
        algebraMap (base I J) _ (localCoord N e 2) := by
  obtain ⟨f,hf⟩ := local_iso N
  obtain ⟨g,hg⟩ := DepthRing.iso (localCoord N)
  refine ⟨f.toRingEquiv.trans g,fun e => ?_⟩
  change g (f _) = _
  rw [hf]
  change g (gen (localCoord N) (e,none)) = _
  rw [depth,hg]

end OSG.DepthTree
