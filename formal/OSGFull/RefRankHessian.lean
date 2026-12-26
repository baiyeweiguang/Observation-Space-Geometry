import OSGFull.RefRankMatrix
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P I J : Type} [DecidableEq P]

def stack (U : K → M3) (q : P → K → V3) : Matrix (P × K × Fin 2) (P × Axis) ℝ :=
  Matrix.of fun r c => if r.1 = c.1 then
    (lens (q r.1 r.2.1) * U r.2.1) r.2.2 c.2 else 0

def side (f : I → K) (U : K → M3) (q : P → K → V3) :=
  block (U ∘ f) (fun a => q a ∘ f)

variable [Fintype K] [Fintype P]

def hessian (U : K → M3) (q : P → K → V3) :=
  (stack U q)ᵀ * stack U q

theorem hessian_apply (U : K → M3) (q : P → K → V3) (a b : P) (i j : Axis) :
    hessian U q (a,i) (b,j) = if a = b then
      ∑ k, ((lens (q a k) * U k)ᵀ * (lens (q a k) * U k)) i j else 0 := by
  rw [hessian,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    by_cases he : a = b
    · subst b
      simp only [stack,Matrix.of_apply,transpose_apply,Matrix.mul_apply,ite_true]
    · simp [stack,he]
  · intro c _ hc
    simp [stack,hc]
  · simp

omit [Fintype K] in
theorem stack_apply (U : K → M3) (q : P → K → V3) (v : P × Axis → ℝ)
    (a : P) (k : K) (j : Fin 2) :
    (stack U q *ᵥ v) (a,k,j) =
      ((lens (q a k) * U k) *ᵥ (fun i => v (a,i))) j := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,stack,Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem hessian_pos {U : K → M3} {q : P → K → V3}
    (h : Function.Injective (stack U q).mulVec) : (hessian U q).PosDef := by
  simpa [hessian] using Matrix.PosDef.conjTranspose_mul_self (stack U q) h

def crossBlock (f : I → K) (g : J → K) (U : K → M3) (q : P → K → V3) :=
  mixed (side f U q) (hessian U q)⁻¹ (side g U q)

variable [Fintype I] [Fintype J]

omit [DecidableEq P] [Fintype K] in
theorem side_bound (f : I → K) (U : K → M3) (q : P → K → V3) :
    (side f U q).rank ≤ cap (Fintype.card I) (Fintype.card P) := upper _ _

theorem cross_bound (f : I → K) (g : J → K) (U : K → M3) (q : P → K → V3) :
    (crossBlock f g U q).rank ≤ cap (Fintype.card I) (Fintype.card P) :=
  (mixed_upper _ _ _).trans (side_bound _ _ _)

theorem cross_copy {f : I → K} {g : J → K} {U : K → M3} {q : P → K → V3}
    (e : I → J) (hU : ∀ i, U (g (e i)) = U (f i)) (hq : ∀ a i, q a (g (e i)) = q a (f i))
    (hp : Function.Injective (stack U q).mulVec) :
    (crossBlock f g U q).rank = (side f U q).rank := by
  apply copy_rank _ (hessian_pos hp).inv _ (fun i => (e i.1,i.2))
  ext a i
  simp [side,block,hU,hq]

end OSG.RefRank
