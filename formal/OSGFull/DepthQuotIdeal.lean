import OSGFull.DepthQuotRows
noncomputable section
open Matrix MvPolynomial OSG.DepthRing
namespace OSG.DepthTree
variable {B I J E L K : Type} [CommRing B]

abbrev Raw (E L K : Type) := MvPolynomial (Gen E L K) ℝ
def ideal (N : Network I J E L K) : Ideal (Raw E L K) :=
  Ideal.span (Set.range (residual N (B := Raw E L K) X))

variable [Algebra ℝ B]

theorem eval_ray (a : Data E L K B) (e : E) (i : Fin 3) :
    (aeval a) (ray (B := Raw E L K) X e i) = ray a e i := by
  fin_cases i <;> simp [ray]

theorem eval_axis (a : Data E L K B) (u : Slot E L K) (i : Fin 3) :
    (aeval a) (cross23 (rot (frame (B := Raw E L K) X u)) i) =
      cross23 (rot (frame a u)) i := by
  fin_cases i <;> simp [rot,cross23,frame]

theorem eval_residual (N : Network I J E L K) (a : Data E L K B) (i : Row E L K) :
    (aeval a) (residual N (B := Raw E L K) X i) = residual N a i := by
  cases i with
  | axis u i => rw [residual,residual,map_sub,eval_axis]; simp [axis,frame]
  | ortho u i j => by_cases h : i=j <;> simp [residual,rot,frame,Matrix.mul_apply,Matrix.one_apply,h]
  | camera l i j => by_cases h : i=j <;> simp [residual,rot,link,frame,Matrix.one_apply,h]
  | _ => simp [residual,sc,iv,lin,rot,tr,axis,link,vertex,act,frame,Matrix.mul_apply,
               mulVec,dotProduct,eval_ray]

theorem ideal_iff (N : Network I J E L K) (a : Data E L K B) :
    ideal N ≤ RingHom.ker (MvPolynomial.aeval (R := ℝ) a) ↔ Valid N a := by
  rw [← rows_iff,ideal,Ideal.span_le]
  constructor
  · intro h i
    rw [← eval_residual]
    exact RingHom.mem_ker.mp (h (Set.mem_range_self i))
  · rintro h _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,eval_residual,h]

end OSG.DepthTree
