import OSGFull.Joined
import Mathlib.LinearAlgebra.Matrix.Rank
noncomputable section
open Matrix
namespace OSG.Cut
abbrev Pt := Fin 3
variable {E F S T : Type} [Fintype S] [DecidableEq S] [Fintype T]

def prefixAction (B : Matrix S Pt ℝ) (C : Matrix Pt E ℝ) (time : S → ℕ) (edge : E → ℕ) :
    Matrix S E ℝ := Matrix.of fun s e => if edge e < time s then (B*C) s e else 0

def proj (B : Matrix S Pt ℝ) := 1 - B * (Bᵀ * B)⁻¹ * Bᵀ

theorem constant_motion (B : Matrix S Pt ℝ) (C : Matrix Pt E ℝ)
    (hi : Function.Injective B.mulVec) :
    (B*C)ᵀ * proj B = 0 := by
  have hp : (Bᵀ * B).PosDef := by
    simpa using (Matrix.PosDef.one (n := S) (R := ℝ)).conjTranspose_mul_mul_same hi
  have hz : Bᵀ * proj B = 0 := by
    rw [proj,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hp.isUnit),Matrix.one_mul,sub_self]
  rw [transpose_mul,Matrix.mul_assoc,hz,Matrix.mul_zero]

def crossing (time : S → ℕ) (k : ℕ) :=
  (∃ s, time s ≤ k) ∧ ∃ s, k+1 < time s

def block (B : Matrix S Pt ℝ) (C : Matrix Pt E ℝ) (D : Matrix Pt F ℝ)
    (t : S → ℕ) (a : E → ℕ) (b : F → ℕ) :=
  (prefixAction B C t a)ᵀ * proj B * prefixAction B D t b

theorem factor (B : Matrix S Pt ℝ) (C : Matrix Pt E ℝ) (D : Matrix Pt F ℝ)
    (t : S → ℕ) (a : E → ℕ) (b : F → ℕ) (k : ℕ)
    (ha : ∀ e, a e ≤ k) (hb : ∀ f, k < b f) (hi : Function.Injective B.mulVec) :
    ∃ U : Matrix E Pt ℝ, ∃ V : Matrix Pt F ℝ, block B C D t a b = U * V ∧
      (¬crossing t k → block B C D t a b = 0) := by
  let X := prefixAction B C t a - B*C
  let Y := prefixAction B D t b
  have hx (s : S) (e : E) (hs : k < t s) : X s e = 0 := by
    simp [X,prefixAction,lt_of_le_of_lt (ha e) hs]
  have hy (s : S) (f : F) (hs : t s ≤ k+1) : Y s f = 0 := by
    simp [Y,prefixAction,not_lt.mpr (hs.trans (hb f))]
  have hxy : Xᵀ * Y = 0 := by
    ext e f
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : k < t s
    · simp [hx s e hs]
    · simp [hy s f (by omega)]
  have h : block B C D t a b = Xᵀ * proj B * Y := by
    simp only [X,transpose_sub,Matrix.sub_mul,constant_motion B C hi,sub_zero]
    rfl
  refine ⟨-(Xᵀ * B), (Bᵀ*B)⁻¹ * Bᵀ * Y, ?_, ?_⟩
  · rw [h,proj,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hxy,zero_sub]
    simp only [Matrix.neg_mul,Matrix.mul_assoc]
  · intro hc
    rw [h]
    by_cases he : ∃ s, t s ≤ k
    · have hz : Y = 0 := by
        ext s f
        exact hy s f (le_of_not_gt fun hl => hc ⟨he,s,hl⟩)
      rw [hz,Matrix.mul_zero]
    · have hz : X = 0 := by
        ext s e
        exact hx s e (lt_of_not_ge fun hl => he ⟨s,hl⟩)
      rw [hz,transpose_zero,Matrix.zero_mul,Matrix.zero_mul]

theorem edge_rank (B : T → Matrix S Pt ℝ) (C : T → Matrix Pt E ℝ)
    (D : T → Matrix Pt F ℝ) (t : T → S → ℕ) (a : E → ℕ) (b : F → ℕ) (k : ℕ)
    (ha : ∀ e, a e ≤ k) (hb : ∀ f, k < b f)
    (hi : ∀ i, Function.Injective (B i).mulVec) [Fintype F]
    [DecidablePred fun i => crossing (t i) k] :
    (∑ i, block (B i) (C i) (D i) (t i) a b).rank ≤
      3 * Fintype.card {i // crossing (t i) k} := by
  classical
  choose U V h hz using fun i => factor (B i) (C i) (D i) (t i) a b k ha hb (hi i)
  let I := {i // crossing (t i) k}
  let L : Matrix E (Pt × I) ℝ := Matrix.of fun e p => U p.2.1 e p.1
  let R : Matrix (Pt × I) F ℝ := Matrix.of fun p f => V p.2.1 p.1 f
  let A := fun i => block (B i) (C i) (D i) (t i) a b
  have eq : ∑ i, A i = L * R := by
    have hs : ∑ i, A i = ∑ i : I, A i.1 := by
      rw [Fintype.sum_subtype_add_sum_subtype (fun i => crossing (t i) k) A |>.symm]
      rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // ¬crossing (t i) k} => A i.1)
        (fun i _ => hz i.1 i.2), add_zero]
    rw [hs]
    ext e f
    simp only [A,h,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,L,R,Matrix.of_apply]
    exact Finset.sum_comm
  change (∑ i, A i).rank ≤ _
  rw [eq]
  exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans (by simp [I,Pt]))
end OSG.Cut
