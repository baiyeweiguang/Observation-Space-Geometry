import OSGFull.DepthTreeIso
open Matrix MvPolynomial OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

variable {I J E L K : Type} [Fintype E]

def pixelInclusion (E L K : Type) : MvPolynomial (E × Fin 2) ℝ →ₐ[ℝ] Raw E L K :=
  aeval fun ek => X (.inr ek)

omit [Fintype E] in
/-- The coordinate change is the identity on the original pixel variables. -/
theorem pixel_square (N : Network I J E L K)
    (f : QuotientRing N ≃ₐ[ℝ] LocalRing N) (hf : ∀ v, f (gens N v)=universal N v) :
    (f.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (ideal N))).comp (pixelInclusion E L K).toRingHom =
      (proj (localCoord N)).comp (includePixels I J E) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,pixelInclusion,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,aeval_C,includePixels,eval₂Hom_C]
    exact f.commutes c
  · rintro ⟨e,i⟩
    simp only [RingHom.comp_apply,pixelInclusion,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,aeval_X,includePixels,eval₂Hom_X']
    exact hf (.inr (e,i))

/-- Exact elimination for the original modified tree equations, before
introducing any shared-pose, shared-point or depth substitutions. -/
theorem elimination (N : Network I J E L K) (F : MvPolynomial (E × Fin 2) ℝ) :
    (∀ s : Pose I J, (∀ e, 0 < ((s.R (N.cam e))ᵀ *ᵥ
        (s.X (N.obj e) - s.C (N.cam e))) 2) → eval (images N.cam N.obj s) F = 0) ↔
      pixelInclusion E L K F ∈ ideal N := by
  obtain ⟨f,hf⟩ := local_iso N
  rw [DepthRing.elimination,← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
  have h : f (Ideal.Quotient.mk (ideal N) (pixelInclusion E L K F)) =
      proj (localCoord N) (includePixels I J E F) := DFunLike.congr_fun (pixel_square N f hf) F
  rw [← f.toRingEquiv.map_eq_zero_iff (x := Ideal.Quotient.mk (ideal N) (pixelInclusion E L K F))]
  change proj (localCoord N) (includePixels I J E F) = 0 ↔ f _ = 0
  rw [h]

end OSG.DepthTree
