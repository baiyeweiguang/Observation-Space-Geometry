import OSGFull.DepthTreePropagation
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree
variable {B I J E L K : Type} [CommRing B]
variable {N : Network I J E L K} {a : Data E L K B} {p : Pack I J E B}

def view (N : Network I J E L K) (p : Pack I J E B) (e : E) :=
  make (p.s e) (p.r e) (p.R (N.cam e)) (p.C (N.cam e))

def assemble (N : Network I J E L K) (p : Pack I J E B) : Data E L K B
  | .inl (.inl e,k) => view N p e k
  | .inl (.inr l,k) => relative (view N p (N.src l)) (view N p (N.dst l)) k
  | .inr (e,k) => p.u e k

theorem Consistent.good (h : Consistent N p) (e : E) : Good (view N p e) :=
  good_make _ _ _ _ (h.2 e).1 (h.1 _).1 (h.1 _).2

theorem Consistent.backproject (h : Consistent N p) (e : E) :
    act (view N p e) (bearing (p.u e)) = p.X (N.obj e) := by
  change (p.s e • p.R (N.cam e)) *ᵥ bearing (p.u e) + p.C (N.cam e) = _
  have he := Matrix.mul_eq_one_comm.mp (h.1 (N.cam e)).1
  rw [smul_mulVec,← mulVec_smul,← (h.2 e).2,mulVec_mulVec,he,one_mulVec,sub_add_cancel]

theorem Consistent.valid (h : Consistent N p) : Valid N (assemble N p) := by
  refine ⟨?_,fun l => compose_relative (h.good _) _,?_,?_⟩
  · rintro (e|l)
    · exact h.good e
    · exact good_relative (h.good _) (h.good _)
  · intro l
    apply relative_camera (h.good (N.src (.inl l))) (w := view N p (N.dst (.inl l)))
    · change p.R _ = p.R _
      rw [N.sameCam]
    · change p.C _ = p.C _
      rw [N.sameCam]
  · intro k
    let l : Edge L K := .inr k
    let v := view N p (N.src l)
    let w := view N p (N.dst l)
    change bearing (p.u (N.src l)) = act (relative v w) (bearing (p.u (N.dst l)))
    apply (h.good (N.src l)).inj
    rw [← compose_act (h.good (N.src l)) (h.good (N.dst l))
      (good_relative (h.good _) (h.good _)) (compose_relative (h.good _) _)]
    rw [h.backproject,h.backproject]
    exact congrArg p.X (N.sameObj k)

theorem Consistent.extract_assemble (h : Consistent N p) : extract N (assemble N p) = p := by
  have hr : (extract N (assemble N p)).R = p.R := by
    funext i
    exact congrArg p.R (Function.surjInv_eq N.obsCam i)
  have hc : (extract N (assemble N p)).C = p.C := by
    funext i
    exact congrArg p.C (Function.surjInv_eq N.obsCam i)
  have hx : (extract N (assemble N p)).X = p.X := by
    funext j
    exact (h.backproject (Function.surjInv N.obsObj j)).trans
      (congrArg p.X (Function.surjInv_eq N.obsObj j))
  change Pack.mk (extract N (assemble N p)).R (extract N (assemble N p)).C
    (extract N (assemble N p)).X p.s p.r p.u = _
  rw [hr,hc,hx]

theorem Valid.recover_view (h : Valid N a) (e : E) :
    view N (extract N a) e = vertex a e :=
  frame_ext (h.extract_ok.good _) (h.vert _) rfl (h.camera e).1 (h.camera e).2

theorem Valid.assemble_extract (h : Valid N a) : assemble N (extract N a) = a := by
  funext u
  rcases u with ⟨e|l,k⟩|⟨e,k⟩
  · exact congrFun (h.recover_view e) k
  · rw [assemble,h.recover_view,h.recover_view,← h.recover_link]
    rfl
  · rfl

end OSG.DepthTree
