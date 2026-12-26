import OSGFull.RefRankInteger
open Matrix Module ObsGeom OSG.LocalFamily
noncomputable section
namespace OSG.RefRank

theorem cast_num (q : XYZ ℤ) (i : Fin 2) (j : Axis) :
    (numerator q i j : ℝ) = numerator (liftPoint q) i j := by
  fin_cases i <;> fin_cases j <;> simp [numerator,liftPoint]

theorem cast_turn (q : XYZ ℤ) (i j : Axis) :
    (turn q i j : ℝ) = turn (liftPoint q) i j := by
  fin_cases i <;> fin_cases j <;> simp [turn,liftPoint]

theorem cast_motion (q : XYZ ℤ) (i : Axis) (j : DOF) :
    (motion q i j : ℝ) = motion (liftPoint q) i j := by
  simp only [motion,Matrix.of_apply,Int.cast_ite,cast_turn,Matrix.one_apply,Int.cast_one,Int.cast_zero]

theorem cast_clear (q : XYZ ℤ) (i : Axis) (j : DOF) :
    ((clearEntry q i j : ℤ) : ℝ) = clearEntry (liftPoint q) i j := by
  simp only [clearEntry,Int.cast_mul,Int.cast_add,cast_num,cast_motion]

theorem clear_feature (q : V3) (i : Axis) (j : DOF) :
    feature 1 q i j = ((q 2)^4)⁻¹ * clearEntry q i j := by
  simp only [feature,Matrix.mul_one,Matrix.mul_apply,transpose_apply,Fin.sum_univ_two,
    Fin.sum_univ_three,lens,Matrix.smul_apply,smul_eq_mul,clearEntry]
  ring

theorem cast_sub (x y : XYZ ℤ) : liftPoint (x-y) = liftPoint x - liftPoint y := by
  funext k
  simp [liftPoint]

variable {t n : ℕ} {C : Fin t → XYZ ℤ} {X : Fin n → XYZ ℤ}

theorem scale_eq (hd : depthsOK C X = true) :
    realZ C X = (clearScale : ℝ) • parallel (liftPoint ∘ C) (liftPoint ∘ X) := by
  simp only [depthsOK,allFin_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
  ext ⟨a,i⟩ ⟨b,j⟩
  let q := X a - C b
  have hz : liftPoint q 2 ≠ 0 := by
    change (q 2 : ℝ) ≠ 0
    exact_mod_cast (hd a b).1.ne'
  have hd' : ((clearScale / (q 2)^4 : ℤ) : ℝ) * (liftPoint q 2)^4 = (clearScale : ℝ) := by
    change ((clearScale / (q 2)^4 : ℤ) : ℝ) * (q 2 : ℝ)^4 = _
    exact_mod_cast (hd a b).2
  change (((clearScale / (q 2)^4 * clearEntry q i j : ℤ) : ℝ)) =
    (clearScale : ℝ) * feature 1 (liftPoint (X a) - liftPoint (C b)) i j
  rw [Int.cast_mul,cast_clear,← cast_sub,clear_feature]
  change _ = (clearScale : ℝ) * (((liftPoint q 2)^4)⁻¹ * clearEntry (liftPoint q) i j)
  rw [← mul_assoc,← hd',mul_assoc _ (_^4) _,mul_inv_cancel₀ (pow_ne_zero 4 hz),mul_one]

theorem from_cert {L : Col t → Row n → ℤ} {d : ℤ}
    (hd : depthsOK C X = true) (hn : d ≠ 0) (h : checks C X L d = true) :
    Function.Injective (parallel (liftPoint ∘ C) (liftPoint ∘ X)).mulVec ∧
      ∀ a i, 0 < ((liftPoint ∘ X) a - (liftPoint ∘ C) i) 2 := by
  constructor
  · intro v w hev
    apply true_certificate hn h
    rw [scale_eq hd,smul_mulVec,smul_mulVec,hev]
  · simp only [depthsOK,allFin_eq,Bool.and_eq_true,decide_eq_true_eq] at hd
    intro a i
    rw [Function.comp_apply,Function.comp_apply,← cast_sub]
    exact Int.cast_pos.mpr (hd a i).1

end OSG.RefRank
