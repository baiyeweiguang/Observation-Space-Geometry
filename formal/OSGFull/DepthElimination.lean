import OSGFull.DepthPose
noncomputable section
open MvPolynomial Matrix
namespace OSG.DepthRing
variable {I J E : Type}
def images (c : E → I) (j : E → J) (s : Pose I J) (r : E × Fin 2) : ℝ :=
  let m := (s.R (c r.1))ᵀ *ᵥ (s.X (j r.1) - s.C (c r.1))
  m r.2.castSucc / m 2

def includePixels (I J E : Type) : MvPolynomial (E × Fin 2) ℝ →+* Poly E (base I J) :=
  eval₂Hom (C.comp (algebraMap ℝ (base I J))) (fun r => X (r.1,some (some r.2)))

variable (c : E → I) (j : E → J)
theorem evaluation (s : Pose I J) (hs : visible (coordinates c j) (evaluate (base I J) s))
    (f : Coord (coordinates c j) →+* ℝ)
    (hf : ∀ b, f (coeff (coordinates c j) b) = evaluate (base I J) s b) :
    (f.comp (proj (coordinates c j))).comp (includePixels I J E) =
      eval (images c j s) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,includePixels,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,eval_C]
    exact hf _
  · rintro ⟨e,i⟩
    rw [RingHom.comp_apply,includePixels,eval₂Hom_X',RingHom.comp_apply,eval_X]
    have h := pixel (coordinates c j) _ hs f hf e i
    rw [exact_coordinate,exact_coordinate] at h
    exact h

/-- Vanishing on all ordinary positive-depth observations is exactly
    membership of the pixel polynomial in the incidence ideal. -/
theorem elimination [Fintype E] (F : MvPolynomial (E × Fin 2) ℝ) :
    (∀ s : Pose I J, (∀ e, 0 < ((s.R (c e))ᵀ *ᵥ (s.X (j e) - s.C (c e))) 2) →
      eval (images c j s) F = 0) ↔
    includePixels I J E F ∈ equations (coordinates c j) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    apply dense c j
    intro s hs f hf
    have h' : ∀ e, 0 < ((s.R (c e))ᵀ *ᵥ (s.X (j e) - s.C (c e))) 2 := by
      intro e
      rw [← exact_coordinate]
      exact hs e
    have hz := h s h'
    rw [← evaluation c j s hs f hf] at hz
    exact hz
  · intro h s hs
    have hv : visible (coordinates c j) (evaluate (base I J) s) := by
      intro e
      rw [exact_coordinate]
      exact hs e
    obtain ⟨f,hf⟩ := specialize _ _ hv
    rw [← evaluation c j s hv f hf,RingHom.comp_apply,RingHom.comp_apply]
    exact (congrArg f h).trans (map_zero f)

theorem localization [Fintype E] :
    ∃ f : Coord (coordinates c j) ≃+* Localization.Away (denom (coordinates c j)),
      ∀ b, f (coeff (coordinates c j) b) = algebraMap (base I J) _ b :=
  iso _

end OSG.DepthRing
