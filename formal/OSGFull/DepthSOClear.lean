import OSGFull.DepthSOQuat
import Mathlib.Algebra.MvPolynomial.Funext
open MvPolynomial Matrix
noncomputable section
namespace OSG.DepthRing

/-- Clearing a finite polynomial expression requires no finiteness of
the ambient sets of variables. Denominators outside a prime stay outside. -/
theorem clear_fraction {α β : Type} (N D : α → MvPolynomial β ℝ) (p : MvPolynomial α ℝ) :
    ∃ n d : MvPolynomial β ℝ, ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (e : β → B) (g : α → B), (∀ a, aeval e (N a) = aeval e (D a)*g a) →
      aeval e n = aeval e d * aeval g p ∧
      ∀ P : Ideal B, P.IsPrime → (∀ a, aeval e (D a) ∉ P) → aeval e d ∉ P := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c,1,fun B _ _ e g _ => ⟨?_,fun P hp _ => ?_⟩⟩
    · simp
    · rw [map_one];exact hp.one_notMem
  | add p q hp hq =>
    obtain ⟨n,d,hn⟩ := hp
    obtain ⟨m,f,hm⟩ := hq
    refine ⟨n*f+m*d,d*f,fun B _ _ e g h => ?_⟩
    obtain ⟨a,b⟩ := hn B e g h
    obtain ⟨c,k⟩ := hm B e g h
    constructor
    · rw [map_add,map_mul,map_mul,map_mul,map_add,a,c]
      ring
    · intro P hP hs
      rw [map_mul]
      exact hP.mul_notMem (b P hP hs) (k P hP hs)
  | mul_X p i hp =>
    obtain ⟨n,d,hn⟩ := hp
    refine ⟨n*N i,d*D i,fun B _ _ e g h => ?_⟩
    obtain ⟨a,b⟩ := hn B e g h
    constructor
    · rw [map_mul,map_mul,map_mul,aeval_X,a,h]
      ring
    · intro P hP hs
      rw [map_mul]
      exact hP.mul_notMem (b P hP hs) (hs i)

abbrev Param (I J : Type) := (I × Fin 4) ⊕ Atom I J
abbrev ParamPoly (I J : Type) := MvPolynomial (Param I J) ℝ
variable {I J B : Type} [CommRing B] [Algebra ℝ B]

def tuple (R : I → Mat3 B) (C : I → Fin 3 → B) (X : J → Fin 3 → B) : Atom I J → B
  | .rot i r c => R i r c
  | .cam i r => C i r
  | .obj j r => X j r

def raw (e : Param I J → B) (i : I) : Spin B := fun k => e (.inl (i,k))
def paramN : Atom I J → ParamPoly I J
  | .rot i r c => form (raw (X : Param I J → ParamPoly I J) i) r c
  | .cam i r => X (.inr (.cam i r))
  | .obj j r => X (.inr (.obj j r))
def paramD : Atom I J → ParamPoly I J
  | .rot i _ _ => sq (raw (X : Param I J → ParamPoly I J) i)
  | .cam _ _ => 1
  | .obj _ _ => 1

theorem eval_form (e : Param I J → B) (i : I) (r c : Fin 3) :
    aeval e (form (raw (X : Param I J → ParamPoly I J) i) r c) = form (raw e i) r c := by
  fin_cases r <;> fin_cases c <;> simp [form,raw]

theorem eval_sq (e : Param I J → B) (i : I) :
    aeval e (sq (raw (X : Param I J → ParamPoly I J) i)) = sq (raw e i) := by simp [sq,raw]

theorem param_eq (e : Param I J → B) (R : I → Mat3 B)
    (h : ∀ i, form (raw e i) = sq (raw e i) • R i) (a : Atom I J) :
    aeval e (paramN a) =
      aeval e (paramD a) * tuple R (fun i r => e (.inr (.cam i r)))
        (fun j r => e (.inr (.obj j r))) a := by
  cases a with
  | rot i r c =>
    rw [paramN,paramD,eval_form,eval_sq,h,tuple]
    rfl
  | cam | obj => simp [paramN,paramD,tuple]

theorem param_avoids (e : Param I J → B) (P : Ideal B) (hp : P.IsPrime)
    (h : ∀ i, sq (raw e i) ∉ P) (a : Atom I J) : aeval e (paramD a) ∉ P := by
  cases a with
  | rot i r c => rw [paramD,eval_sq];exact h i
  | cam | obj => rw [paramD,map_one];exact hp.one_notMem

end OSG.DepthRing
