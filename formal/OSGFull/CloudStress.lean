import OSGFull.Stereo
import OSGFull.Cut
import RankSix
open Matrix ObsGeom Module
noncomputable section
namespace OSG.Cloud
abbrev Mat (T : Type) := Matrix T (Fin 3) ℝ
variable {T : Type} [Fintype T]

def ones (T : Type) : Matrix T (Fin 1) ℝ := Matrix.of fun _ _ => 1
def dual (P : Mat T) := P * (Pᵀ * P)⁻¹
def L (P S : Mat T) := OSGShape.stress P (dual P) S
def equilibrated (P S : Mat T) :=
  Pᵀ * ones T = 0 ∧ Sᵀ * ones T = 0 ∧ Sᵀ * P = Pᵀ * S

theorem actual_rank (P S : Mat T) : (L P S).rank ≤ 6 := by
  obtain ⟨A,B,ha,he⟩ := OSGShape.rankSix P (dual P) S
  rw [L,he,← ha]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

theorem full (P : Mat T) (hr : P.rank = 3) : IsUnit (Pᵀ * P).det := by
  classical
  have hi : Function.Injective P.mulVec := by
    have h := P.mulVecLin.finrank_range_add_finrank_ker
    change P.rank + _ = _ at h
    rw [hr,finrank_pi,Fintype.card_fin] at h
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega) :
      LinearMap.ker P.mulVecLin = ⊥)
  have hp : (Pᵀ * P).PosDef := by
    simpa using (Matrix.PosDef.one (n := T) (R := ℝ)).conjTranspose_mul_mul_same hi
  exact (isUnit_iff_isUnit_det _).mp hp.isUnit

theorem representation (P S : Mat T) (hr : P.rank = 3) (h : equilibrated P S) :
    (L P S)ᵀ = L P S ∧ (L P S).rank ≤ 6 ∧ L P S * ones T = 0 ∧ L P S * P = S := by
  obtain ⟨hP,hS,hm⟩ := h
  have hu : (dual P)ᵀ * P = 1 := by
    rw [dual,transpose_mul,transpose_nonsing_inv,transpose_mul,transpose_transpose,
      Matrix.mul_assoc,nonsing_inv_mul _ (full _ hr)]
  have hc : (dual P)ᵀ * ones T = 0 := by
    rw [dual,transpose_mul,Matrix.mul_assoc,hP,Matrix.mul_zero]
  exact ⟨OSGShape.symmetric _ _ _ hm,actual_rank _ _,OSGShape.centered _ _ _ _ hc hS,
    OSGShape.action _ _ _ hu hm⟩

def Q (A : Matrix T T ℝ) (P : Mat T) : ℝ := (Pᵀ * A * P).trace
def row (u : V3) : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ => u

theorem rigid (A : Matrix T T ℝ) (P : Mat T) (R : M3) (u : V3)
    (ha : Aᵀ = A) (hc : A * ones T = 0) (hr : Proper R) :
    Q A (P * Rᵀ + ones T * row u) = Q A P := by
  have he := congrArg Matrix.transpose hc
  rw [transpose_mul,ha,transpose_zero] at he
  have hu : Pᵀ * A * (ones T * row u) = 0 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A,hc,Matrix.zero_mul,Matrix.mul_zero]
  simp only [Q,transpose_add,transpose_mul,transpose_transpose,Matrix.add_mul,
      Matrix.mul_assoc (row u)ᵀ,he,Matrix.mul_zero,add_zero,Matrix.mul_add]
  rw [Matrix.mul_assoc R Pᵀ,Matrix.mul_assoc R,Matrix.mul_assoc R,hu,Matrix.mul_zero,add_zero,
    ← Matrix.mul_assoc (Pᵀ * A),← Matrix.mul_assoc R,trace_mul_cycle,hr.1,Matrix.one_mul]

theorem pairing (S X : Mat T) :
    (Sᵀ * X).trace = ∑ t, S t ⬝ᵥ X t := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,dotProduct]
  rw [Finset.sum_comm]

theorem expand (A : Matrix T T ℝ) (P S X : Mat T) (ha : Aᵀ = A) (hp : A * P = S) :
    Q A (P + X) = Q A P + 2 * (∑ t, S t ⬝ᵥ X t) + Q A X := by
  have he : Pᵀ * A = Sᵀ := by rw [← hp,transpose_mul,ha]
  have hh : (Xᵀ * A * P).trace = (Sᵀ * X).trace := by
    rw [Matrix.mul_assoc,hp,← trace_transpose,transpose_mul,transpose_transpose]
  simp only [Q,transpose_add,Matrix.add_mul,Matrix.mul_add,trace_add,hh,← pairing]
  rw [he]
  ring
end OSG.Cloud
