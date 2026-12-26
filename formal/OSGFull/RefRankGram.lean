import OSGFull.RefRankFeature
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def mixed (A : Matrix X Y ℝ) (W : Matrix X X ℝ) (B : Matrix X Z ℝ) :=
  Aᵀ * (-W) * B

theorem weighted_kernel (A : Matrix X Y ℝ) {W : Matrix X X ℝ} (h : W.PosDef) :
    LinearMap.ker (mixed A W A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    mixed,← mulVec_mulVec,← mulVec_mulVec,neg_mulVec,mulVec_neg,neg_eq_zero]
  constructor
  · intro hn
    by_contra hv
    have hp : 0 < (A *ᵥ v) ⬝ᵥ (W *ᵥ (A *ᵥ v)) := by
      simpa using h.dotProduct_mulVec_pos hv
    have he := congrArg (fun w => v ⬝ᵥ w) hn
    dsimp only at he
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_zero] at he
    exact hp.ne' he
  · intro he
    rw [he,mulVec_zero,mulVec_zero]

theorem weighted_rank (A : Matrix X Y ℝ) {W : Matrix X X ℝ} (h : W.PosDef) :
    (mixed A W A).rank = A.rank := by
  have h1 := (mixed A W A).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [weighted_kernel A h] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

theorem column_rank (A : Matrix X Y ℝ) (f : Z → Y) :
    (A.submatrix id f).rank ≤ A.rank := by
  rw [← Matrix.rank_transpose (A.submatrix id f),← Matrix.rank_transpose A]
  exact Matrix.rank_submatrix_le f (Equiv.refl X) Aᵀ

theorem mixed_upper (A : Matrix X Y ℝ) (W : Matrix X X ℝ) (B : Matrix X Z ℝ) :
    (mixed A W B).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_transpose A).le)

theorem copy_rank (A : Matrix X Y ℝ) {W : Matrix X X ℝ} (h : W.PosDef)
    (B : Matrix X Z ℝ) (f : Y → Z) (he : B.submatrix id f = A) :
    (mixed A W B).rank = A.rank := by
  apply le_antisymm (mixed_upper A W B)
  have hc := column_rank (mixed A W B) f
  have hm : (mixed A W B).submatrix id f = mixed A W A := by
    unfold mixed
    rw [Matrix.submatrix_mul _ _ id id f Function.bijective_id,he]
    rfl
  rwa [hm,weighted_rank A h] at hc

variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]

theorem bound (U : I → M3) (q : P → I → V3)
    (W : Matrix (P × Axis) (P × Axis) ℝ) (V : J → M3) (r : P → J → V3) :
    (mixed (block U q) W (block V r)).rank ≤ cap (Fintype.card I) (Fintype.card P) :=
  (mixed_upper _ _ _).trans (upper U q)

theorem parallel_copy (C : I → V3) (D : J → V3) (T : P → V3) (f : I → J)
    (he : ∀ i, D (f i) = C i) {W : Matrix (P × Axis) (P × Axis) ℝ} (h : W.PosDef) :
    (mixed (parallel C T) W (parallel D T)).rank = (parallel C T).rank := by
  apply copy_rank _ h _ (fun i => (f i.1,i.2))
  ext a i
  simp [parallel,block,he]

end OSG.RefRank
