import Integrated.Schur
import OSGFull.Chart
open Matrix OSGProof
noncomputable section
namespace OSG.Guard
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O] [DecidableEq C] [DecidableEq P]

theorem regular (J : Design C P O) (h : Function.Injective J.push) : J.regular := by
  have hk (u : State C P) (he : J.pull (J.push u) = 0) : u = 0 := by
    have hz := J.duality (J.push u) u
    rw [he] at hz
    have hg : pair (0 : State C P) u = 0 := by simp [pair]
    apply h
    rw [dotProduct_self_eq_zero.mp (hz.trans hg)]
    simp [Design.push]
  have hd : Function.Injective J.b.mulVec := by
    intro x y he
    have hh : J.push (0,x) = J.push (0,y) := by simp [Design.push,he]
    exact congrArg Prod.snd (h hh)
  have hp : J.D.PosDef := by
    classical
    simpa [Design.D] using (PosDef.one (n := O) (R := ℝ)).conjTranspose_mul_mul_same hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  refine ⟨hu,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)⟩
  intro x y he
  let u := x-y
  let v := -(J.D⁻¹ *ᵥ (J.R *ᵥ u))
  have hs : J.S *ᵥ u = 0 := by rw [show u=x-y from rfl,mulVec_sub,he,sub_self]
  have ha : J.A *ᵥ u + J.B *ᵥ v = 0 := by
    rw [Design.S,Matrix.sub_mulVec,← mulVec_mulVec,← mulVec_mulVec] at hs
    unfold v
    rw [mulVec_neg,← sub_eq_add_neg]
    exact hs
  have hb : J.R *ᵥ u + J.D *ᵥ v = 0 := by
    unfold v
    rw [mulVec_neg,Design.inv_apply _ hu,add_neg_cancel]
  have hc : J.pull (J.push (u,v)) = 0 := by
    simp only [Design.pull,Design.push,mulVec_add,mulVec_mulVec]
    exact Prod.ext ha hb
  exact sub_eq_zero.mp (congrArg Prod.fst (hk _ hc))
end OSG.Guard
