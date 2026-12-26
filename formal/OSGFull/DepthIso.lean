import OSGFull.DepthRing
noncomputable section
open MvPolynomial
namespace OSG.DepthRing
variable {B E : Type} [CommRing B] [Fintype E]
variable (p : E → Fin 3 → B)

/-- After propagation of the common poses and points, the depth and
    pixel equations present the localization, including over base
    rings with zero divisors. -/
theorem iso : ∃ f : Coord p ≃+* Localization.Away (denom p),
    ∀ a, f (coeff p a) = algebraMap B _ a := by
  let S := Localization.Away (denom p)
  obtain ⟨f,hf⟩ := lift p (algebraMap B S) (IsLocalization.Away.algebraMap_isUnit _)
  let g : S →+* Coord p := IsLocalization.Away.lift (denom p) (unit_product p)
  have hg (a : B) : g (algebraMap B S a) = coeff p a :=
    IsLocalization.Away.lift_eq _ (unit_product p) _
  have h1 : f.comp g = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (denom p))
    apply RingHom.ext
    intro a
    exact (congrArg f (hg a)).trans (hf a)
  have h2 : g.comp f = RingHom.id (Coord p) :=
    ext p fun a => (congrArg g (hf a)).trans (hg a)
  exact ⟨RingEquiv.ofRingHom f g h1 h2,hf⟩

omit [Fintype E] in
theorem ideal_test (F : Poly E B) :
    F ∈ equations p ↔ ∀ (D : Type) [CommRing D] (g : B →+* D)
      (r : E → D) (_ : ∀ e, g (p e 2) * r e = 1),
      eval₂Hom g (fun i : Index E => match i.2 with
        | none => g (p i.1 2)
        | some j => r i.1 * g (num p i.1 j)) F = 0 := by
  constructor
  · intro h D _ g r hr
    let u : Index E → D := fun i => match i.2 with
      | none => g (p i.1 2)
      | some j => r i.1 * g (num p i.1 j)
    have hk : equations p ≤ RingHom.ker (eval₂Hom g u) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨e,_|j⟩,rfl⟩
      · rw [SetLike.mem_coe,RingHom.mem_ker,relation,map_sub,sub_eq_zero]
        simp [u]
      · rw [SetLike.mem_coe,RingHom.mem_ker,relation,map_sub,sub_eq_zero,map_mul]
        simp [u,← mul_assoc,hr]
    exact RingHom.mem_ker.mp (hk h)
  · intro h
    let g := coeff p
    let r := fun e => gen p (e,some none)
    have hr : ∀ e, g (p e 2)*r e = 1 := by
      intro e
      unfold g r
      rw [pinhole,num,map_one]
    let u : Index E → Coord p := fun i => match i.2 with
      | none => g (p i.1 2)
      | some j => r i.1 * g (num p i.1 j)
    have he : eval₂Hom g u = proj p := by
      refine MvPolynomial.ringHom_ext (fun a => eval₂Hom_C _ _ _) ?_
      rintro ⟨e,_|j⟩
      · rw [eval₂Hom_X']
        exact (depth p e).symm
      · rw [eval₂Hom_X']
        change r e * g (num p e j) = gen p (e,some j)
        apply (depth_unit p e).mul_right_inj.mp
        rw [← mul_assoc,show coeff p (p e 2)*r e = 1 from hr e,one_mul,pinhole]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change proj p F = 0
    rw [← he]
    exact h _ g r hr

end OSG.DepthRing
