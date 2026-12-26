import OSGFull.DepthTreeAssemble
import OSGFull.DepthQuot
open Matrix OSG.DepthRing MvPolynomial
noncomputable section
namespace OSG.DepthTree

variable {I J E L K A B : Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
variable {N : Network I J E L K} {a : Data E L K A}

def Pack.map (p : Pack I J E A) (f : A →ₐ[ℝ] B) : Pack I J E B where
  R := fun i => Matrix.of (fun r c => f (p.R i r c))
  C := fun i r => f (p.C i r)
  X := fun j r => f (p.X j r)
  s := fun e => f (p.s e)
  r := fun e => f (p.r e)
  u := fun e i => f (p.u e i)

theorem Valid.map (h : Valid N a) (f : A →ₐ[ℝ] B) : Valid N (f ∘ a) := by
  rw [← ideal_iff] at h ⊢
  have he : aeval (R := ℝ) (f ∘ a) = f.comp (aeval a) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [he]
  intro p hp
  rw [RingHom.mem_ker,AlgHom.comp_apply,RingHom.mem_ker.mp (h hp),map_zero]

theorem map_extract (N : Network I J E L K) (a : Data E L K A) (f : A →ₐ[ℝ] B) :
    extract N (f ∘ a) = (extract N a).map f := by
  have he (e : E) :
      act (vertex (f ∘ a) e) (ray (f ∘ a) e) = fun r => f (act (vertex a e) (ray a e) r) := by
    funext r
    simp [act,vertex,lin,tr,frame,ray]
    rfl
  unfold extract Pack.map
  simp only [he]
  rfl

omit [Algebra ℝ A] in
theorem valid_ext {a b : Data E L K A} (ha : Valid N a) (hb : Valid N b)
    (he : extract N a = extract N b) : a=b :=
  ha.assemble_extract.symm.trans ((congrArg (assemble N) he).trans hb.assemble_extract)

end OSG.DepthTree
