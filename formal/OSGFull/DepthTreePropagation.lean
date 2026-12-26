import OSGFull.DepthTreeFrames
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

structure Pack (I J E B : Type) where
  R : I → Mat3 B
  C : I → Vec B
  X : J → Vec B
  s : E → B
  r : E → B
  u : E → Fin 2 → B

variable {B I J E L K : Type} [CommRing B]
variable {N : Network I J E L K} {a : Data E L K B}

def bearing (u : Fin 2 → B) : Vec B := ![u 0,u 1,1]

def Consistent (N : Network I J E L K) (p : Pack I J E B) :=
  (∀ i, (p.R i)ᵀ * p.R i = 1 ∧ (p.R i).det=1) ∧
  ∀ e, p.s e * p.r e = 1 ∧
    (p.R (N.cam e))ᵀ *ᵥ (p.X (N.obj e) - p.C (N.cam e)) = p.s e • bearing (p.u e)

def extract (N : Network I J E L K) (a : Data E L K B) : Pack I J E B where
  R := fun i => rot (vertex a (Function.surjInv N.obsCam i))
  C := fun i => tr (vertex a (Function.surjInv N.obsCam i))
  X := fun j => act (vertex a (Function.surjInv N.obsObj j)) (ray a (Function.surjInv N.obsObj j))
  s := fun e => sc (vertex a e)
  r := fun e => iv (vertex a e)
  u := fun e k => a (.inr (e,k))

theorem propagate {A : Type} {rel : E → E → Prop} (x : E → A)
    (h : ∀ e f, rel e f → x e=x f) {e f : E} (path : Relation.EqvGen rel e f) :
    x e=x f := by
  induction path with
  | rel u v p => exact h u v p
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem Valid.vert (h : Valid N a) (e : E) : Good (vertex a e) := h.1 (.inl e)
theorem Valid.edge (h : Valid N a) (l : Edge L K) : Good (link a l) := h.1 (.inr l)

theorem Valid.camera (h : Valid N a) (e : E) :
    (extract N a).R (N.cam e) = rot (vertex a e) ∧
    (extract N a).C (N.cam e) = tr (vertex a e) := by
  have eq := N.linkCam (Function.surjInv N.obsCam (N.cam e)) e (Function.surjInv_eq N.obsCam _)
  apply Prod.mk.inj
  apply propagate (fun f => (rot (vertex a f),tr (vertex a f))) _ eq
  rintro _ _ ⟨l,rfl,rfl⟩
  obtain ⟨_,hr,ht⟩ := h.2.1 (.inl l)
  obtain ⟨hi,hz⟩ := h.2.2.1 l
  rw [hi,Matrix.mul_one] at hr
  rw [act,hz,mulVec_zero,zero_add] at ht
  exact Prod.ext hr.symm ht.symm

theorem Valid.track (h : Valid N a) (e : E) :
    (extract N a).X (N.obj e) = act (vertex a e) (ray a e) := by
  have eq := N.linkObj (Function.surjInv N.obsObj (N.obj e)) e (Function.surjInv_eq N.obsObj _)
  apply propagate (fun f => act (vertex a f) (ray a f)) _ eq
  rintro _ _ ⟨k,rfl,rfl⟩
  dsimp only
  rw [h.2.2.2 k]
  exact (compose_act (h.vert _) (h.vert _) (h.edge _) (h.2.1 (.inr k)) _).symm

theorem Valid.extract_ok (h : Valid N a) : Consistent N (extract N a) := by
  constructor
  · intro i
    have hi := h.vert (Function.surjInv N.obsCam i)
    exact ⟨hi.orth,hi.det⟩
  intro e
  refine ⟨(h.vert e).1,?_⟩
  rw [(h.camera e).1,(h.camera e).2,h.track e,act,add_sub_cancel_right,(h.vert e).2.1,
    smul_mulVec,mulVec_smul,mulVec_mulVec,(h.vert e).orth,one_mulVec]
  rfl

theorem Valid.recover_link (h : Valid N a) (l : Edge L K) :
    link a l = relative (vertex a (N.src l)) (vertex a (N.dst l)) :=
  unique_link (h.vert _) (h.vert _) (h.edge _) (h.2.1 l)

end OSG.DepthTree
