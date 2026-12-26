import OSGFull.RefRankEnvelope
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
  {s : Scene K P} {z : Params K → Points P} {F : Params K → ℝ}

theorem Profile.off_diagonal (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) {i j : K} (hij : i ≠ j) (d e : DOF) :
    second F 0 (basisVector j e) (basisVector i d) =
      (block (orientation s) (sight s)).col (i,d) ⬝ᵥ
        ((-(hessian (orientation s) (sight s))⁻¹) *ᵥ
        (block (orientation s) (sight s)).col (j,e)) := by
  rw [h.reduced hs,add_dotProduct,disjoint_pose s hij.symm,zero_add,dotProduct_comm,
    dotProduct_mulVec,← mulVec_transpose,coupling,h.solve hs he]

theorem Profile.schur (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) (A : Cut K) :
    cutMatrix A F 0 =
      crossBlock (fun i : A.1 => i.val) (fun j : ↥(A.1ᶜ) => j.val)
        (orientation s) (sight s) := by
  ext i j
  have hn : i.1.val ≠ j.1.val := fun he' =>
    (Finset.mem_compl.mp j.1.property) (he' ▸ i.1.property)
  rw [cutMatrix,Matrix.of_apply,h.off_diagonal hs he hn,crossBlock,mixed,Matrix.mul_assoc]
  rfl

theorem Profile.reference_rank (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) (A : Cut K) :
    (cutMatrix A F 0).rank = cap (min A.1.card A.1ᶜ.card) (Fintype.card P) := by
  rw [h.schur hs he]
  exact he.2.2 A

end OSG.RefRank
