import OSGFull.DepthQuotIdeal
noncomputable section
open Matrix MvPolynomial OSG.DepthRing
namespace OSG.DepthTree
variable {B I J E L K : Type} [CommRing B]

abbrev QuotientRing (N : Network I J E L K) := Raw E L K ⧸ ideal N

def gens (N : Network I J E L K) : Data E L K (QuotientRing N) :=
  fun v => Ideal.Quotient.mk (ideal N) (X v)

theorem gens_valid (N : Network I J E L K) : Valid N (gens N) := by
  rw [← ideal_iff]
  have he : aeval (R := ℝ) (gens N) = Ideal.Quotient.mkₐ ℝ (ideal N) :=
    MvPolynomial.algHom_ext fun v => aeval_X _ v
  rw [he]
  exact fun _ hx => RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

variable [Algebra ℝ B]

theorem quotient_lift (N : Network I J E L K) (a : Data E L K B) (h : Valid N a) :
    ∃ f : QuotientRing N →ₐ[ℝ] B, ∀ v, f (gens N v) = a v := by
  refine ⟨Ideal.Quotient.liftₐ (ideal N) (aeval a)
    (fun _ hx => RingHom.mem_ker.mp ((ideal_iff N a).mpr h hx)),?_⟩
  exact fun v => aeval_X _ v

theorem quotient_unique (N : Network I J E L K) {f g : QuotientRing N →ₐ[ℝ] B}
    (h : ∀ v, f (gens N v) = g (gens N v)) : f = g :=
  Ideal.Quotient.algHom_ext ℝ (MvPolynomial.algHom_ext h)

end OSG.DepthTree
