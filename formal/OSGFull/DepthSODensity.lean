import OSGFull.DepthSOChart
import OSGFull.DepthSOClear
open Matrix MvPolynomial
noncomputable section
namespace OSG.DepthRing

variable {I J B : Type} [CommRing B] [Algebra ℝ B]

omit [Algebra ℝ B] in
theorem detect (z : B) (h : ∀ P : Ideal B, P.IsPrime → ∃ d ∉ P, d*z=0) : z=0 := by
  let A : Ideal B := LinearMap.ker (LinearMap.mulRight B z)
  by_contra hn
  have ha : A ≠ ⊤ := by
    intro e
    have hz : (1:B) ∈ A := e.symm ▸ Submodule.mem_top
    exact hn ((one_mul z).symm.trans (show 1*z=0 from hz))
  obtain ⟨P,hP,hs⟩ := A.exists_le_maximal ha
  obtain ⟨d,hd,he⟩ := h P hP.isPrime
  exact hd (hs he)

/-- Every polynomial relation at real poses holds over every real algebra
satisfying the listed rotation relations. This includes rings with nilpotents. -/
theorem pose_identity (p : MvPolynomial (Atom I J) ℝ)
    (h : ∀ s : Pose I J, eval (fun a => variableAt a s) p=0)
    (R : I → Mat3 B) (C : I → Fin 3 → B) (X : J → Fin 3 → B)
    (ho : ∀ i, (R i)ᵀ * R i = 1) (hd : ∀ i, (R i).det=1) :
    aeval (tuple R C X) p = 0 := by
  obtain ⟨n,d,hnd⟩ := clear_fraction paramN paramD p
  have hn : n=0 := by
    apply MvPolynomial.funext
    intro e
    choose A ha he using fun i => form_real (raw e i)
    let s : Pose I J := ⟨A,fun i r => e (.inr (.cam i r)),fun j r => e (.inr (.obj j r)),ha⟩
    have hs : tuple A s.C s.X = fun a => variableAt a s := by
      funext a
      cases a <;> rfl
    have hh := (hnd ℝ e (tuple A s.C s.X) (param_eq e A he)).1
    rw [hs,aeval_eq_eval,aeval_eq_eval,h,mul_zero] at hh
    rw [hh,map_zero]
  apply detect
  intro P hp
  choose q hq hx using fun i => spin_chart (R i) (ho i) (hd i) P hp
  let e : Param I J → B := Sum.elim (fun v => q v.1 v.2) (tuple R C X)
  obtain ⟨he,hf⟩ := hnd B e (tuple R C X) (param_eq e R hq)
  rw [hn,map_zero] at he
  exact ⟨aeval e d,hf P hp (param_avoids e P hp hx),he.symm⟩

end OSG.DepthRing
