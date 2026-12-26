import ObsGeom.Shape
import OSGFull.Hypersurface
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Matrix ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Four
abbrev Cloud := Fin 4 → V3
def code (a b d : V3) : Fin 6 → ℝ :=
  ![a ⬝ᵥ a, a ⬝ᵥ b, b ⬝ᵥ b, a ⬝ᵥ d, b ⬝ᵥ d, (a ⨯₃ b) ⬝ᵥ d]
def shape (P : Cloud) := code (off P 0 1) (off P 0 2) (off P 0 3)

theorem six (P Q : Cloud) : shape P = shape Q ↔ SameShape P Q 0 1 2 := by
  constructor
  · intro h
    have a : off P 0 1 ⬝ᵥ off P 0 1 = off Q 0 1 ⬝ᵥ off Q 0 1 := congrFun h 0
    have b : off P 0 1 ⬝ᵥ off P 0 2 = off Q 0 1 ⬝ᵥ off Q 0 2 := congrFun h 1
    have c : off P 0 2 ⬝ᵥ off P 0 2 = off Q 0 2 ⬝ᵥ off Q 0 2 := congrFun h 2
    refine ⟨a,b,c,?_⟩
    intro j
    fin_cases j
    · simp [off]
    · funext i
      have b' : off P 0 2 ⬝ᵥ off P 0 1 = off Q 0 2 ⬝ᵥ off Q 0 1 := by
        rw [dotProduct_comm,b,dotProduct_comm]
      fin_cases i
      · exact a
      · exact b'
      · change (_ ⨯₃ _) ⬝ᵥ off P 0 1 = (_ ⨯₃ _) ⬝ᵥ off Q 0 1
        rw [dotProduct_comm,dot_self_cross,dotProduct_comm (_ ⨯₃ _),dot_self_cross]
    · funext i
      fin_cases i
      · exact b
      · exact c
      · change (_ ⨯₃ _) ⬝ᵥ off P 0 2 = (_ ⨯₃ _) ⬝ᵥ off Q 0 2
        rw [dotProduct_comm,dot_cross_self,dotProduct_comm (_ ⨯₃ _),dot_cross_self]
    · funext i
      fin_cases i
      · exact congrFun h 3
      · exact congrFun h 4
      · exact congrFun h 5
  · rintro ⟨a,b,c,h⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact congrFun (h 3) 0
    · exact congrFun (h 3) 1
    · exact congrFun (h 3) 2

theorem scale (P : Cloud) (s : ℝ) (i : Fin 6) :
    shape (s • P) i = (if i = 5 then s^3 else s^2) * shape P i := by
  have h (j : Fin 4) : off (s • P) 0 j = s • off P 0 j := by simp [off,smul_sub]
  unfold shape
  simp only [h]
  fin_cases i <;> simp [code,smul_dotProduct,dotProduct_smul,map_smul] <;> ring

set_option maxHeartbeats 1000000 in
theorem smooth : ContDiff ℝ ∞ shape := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [shape,code,off,cross_apply,dotProduct,Fin.sum_univ_succ] <;> fun_prop
end OSG.Four
