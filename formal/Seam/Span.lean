import Seam.Normal
/-! The pairwise tilt, depth and spin constraints in the normal-span proof. -/
noncomputable section
namespace Seam

theorem vanishing_product {x y a b : ℝ} (h : x ≠ 0 ∨ y ≠ 0)
    (p : y*a=0) (q : x*b=0) (r : y*b-x*a=0) : a=0 ∧ b=0 := by
  rcases h with hx|hy
  · have hb := (mul_eq_zero.mp q).resolve_left hx
    rw [hb,mul_zero] at r
    exact ⟨(mul_eq_zero.mp (by linarith : x*a=0)).resolve_left hx,hb⟩
  have ha := (mul_eq_zero.mp p).resolve_left hy
  rw [ha,mul_zero] at r
  exact ⟨ha,(mul_eq_zero.mp (by linarith : y*b=0)).resolve_left hy⟩

theorem pair_rigidity {x y c a b l : ℝ} (h : x ≠ 0 ∨ y ≠ 0)
    (test : ∀ s t : ℝ, (s*y-t*x-c)*(s*a+t*b-l/2)=0) :
    a=0 ∧ b=0 ∧ l=0 := by
  have ht := test 0 0
  have h1 : y*a=0 := by linarith [test 1 0,test (-1) 0]
  have h2 : x*b=0 := by linarith [test 0 1,test 0 (-1)]
  have h3 : y*b-x*a=0 := by linarith [test 1 1,test (-1) (-1)]
  obtain ⟨ha,hb⟩ := vanishing_product h h1 h2 h3
  subst a
  subst b
  have hx : x*l=0 := by linarith [test 0 1]
  have hy : y*l=0 := by linarith [test 1 0]
  refine ⟨rfl,rfl,?_⟩
  rcases h with h|h
  · exact (mul_eq_zero.mp hx).resolve_left h
  exact (mul_eq_zero.mp hy).resolve_left h

theorem tilt_reduction (xi yi xj yj a b c d l m s t : ℝ) :
    ((s-xi/2)*(s*a+t*b-l/2)-(s-xj/2)*(s*c+t*d-m/2))*(yi-yj)-
    ((t-yi/2)*(s*a+t*b-l/2)-(t-yj/2)*(s*c+t*d-m/2))*(xi-xj) =
    (s*(yi-yj)-t*(xi-xj)-(xi*(yi-yj)-yi*(xi-xj))/2)*
    (s*(a-c)+t*(b-d)-(l-m)/2) := by ring

theorem spin_rigidity {x y a b c d : ℝ} (h : x ≠ 0 ∨ y ≠ 0)
    (test : ∀ s t : ℝ, (a-t*(c-d))*y-(b+s*(c-d))*x=0) : c=d := by
  have h0 := test 0 0
  have hx : x*(c-d)=0 := by linarith [test 1 0]
  have hy : y*(c-d)=0 := by linarith [test 0 1]
  apply sub_eq_zero.mp
  rcases h with h|h
  · exact (mul_eq_zero.mp hx).resolve_left h
  exact (mul_eq_zero.mp hy).resolve_left h

theorem affine_shape {I : Type*} (P A : I → ℝ) (w : ℝ) (Q : I → ℝ)
    (h : ∃ u l : ℝ, ∀ i, A i/2-w*Q i/2=u+l*P i) :
    ∃ u l : ℝ, ∀ i, A i=u+l*P i+w*Q i := by
  obtain ⟨u,l,h⟩ := h
  exact ⟨2*u,2*l,fun i => by linarith [h i]⟩

theorem scale_motion (x y a b h l : ℝ)
    (ha : a=l*x) (hb : b=l*y) (hh : h= -2*l) :
    a+x*h/2=0 ∧ b+y*h/2=0 := by
  rw [ha,hb,hh]
  constructor <;> ring

end Seam
