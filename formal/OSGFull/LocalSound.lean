import OSGFull.LocalInteger
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily

theorem foldZ_eq {n : ℕ} (f : Fin n → ℤ) : foldZ f = ∑ i, f i := by
  unfold foldZ
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldr_succ, Fin.sum_univ_succ]; exact congrArg (f 0 + ·) (ih _)

theorem allFin_eq {n : ℕ} (f : Fin n → Bool) : allFin f = true ↔ ∀ i, f i = true := by
  unfold allFin
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ, Fin.forall_fin_succ, Bool.and_eq_true]
    exact and_congr_right fun _ => ih _

def matrixR (g : Block) : Matrix (EqIndex g) (Aux g) ℝ :=
  Matrix.of fun i j => (coeffZ g i j : ℝ)

theorem certified {g : Block} {B : Aux g → EqIndex g → ℤ} {d : ℤ}
    (hd : d ≠ 0) (h : verify g B d = true) : Function.Injective (matrixR g).mulVec := by
  simp only [verify,allFin_eq,beq_iff_eq,foldZ_eq] at h
  let L : Matrix (Aux g) (EqIndex g) ℝ := Matrix.of fun i j => (B i j : ℝ)
  have he : L * matrixR g = (d : ℝ) • (1 : Matrix (Aux g) (Aux g) ℝ) := by
    ext ⟨i,j,k⟩ ⟨a,b,c⟩
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,L,matrixR,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,mul_ite,mul_one,mul_zero]
    have t := congrArg (Int.cast (R := ℝ)) (h i j k a b c)
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_ite,Int.cast_zero] using t
  intro u v huv
  have t := congrArg L.mulVec huv
  rw [mulVec_mulVec,mulVec_mulVec,he,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at t
  exact smul_right_injective (Aux g → ℝ) (show (d : ℝ) ≠ 0 by exact_mod_cast hd) t

end OSG.LocalFamily
