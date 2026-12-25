import ObsGeom.PriceSupport
/-! A balanced witness is an edge-vector assignment annihilating all vertex
differences. A strict margin can certify an entire cell of matrices. -/
noncomputable section
namespace ObsGeom
open Matrix Finset

def affineScore (f : V3) (x y : ℝ) := f 0*x + f 1*y + f 2
def edgeMargin (f : V3) (a b r t : ℝ) :=
  affineScore f a b - |f 0| *r - |f 1| *t

theorem box_scalar (c x a r : ℝ) (hx : |x-a| ≤ r) :
    c*a - |c| *r ≤ c*x := by
  have h : |c*(x-a)| ≤ |c| *r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  linarith [(abs_le.mp h).1]

theorem box_margin (f : V3) (a b x y r t : ℝ) (hx : |x-a| ≤ r) (hy : |y-b| ≤ t) :
    edgeMargin f a b r t ≤ affineScore f x y := by
  unfold edgeMargin affineScore
  linarith [box_scalar (f 0) _ _ _ hx,box_scalar (f 1) _ _ _ hy]

theorem margin_cell (f g : V3) (a b x y r t d : ℝ) (hd : 0 ≤ d)
    (delta : ∀ j, |g j-f j| ≤ d) (hx : |x-a| ≤ r) (hy : |y-b| ≤ t) :
    edgeMargin f a b r t - d*(1+|a|+r+|b|+t) ≤ affineScore g x y := by
  have h₁ : |x| ≤ |a|+r := by
    have h := abs_add_le (x-a) a
    rw [sub_add_cancel] at h; linarith
  have h₂ : |y| ≤ |b|+t := by
    have h := abs_add_le (y-b) b
    rw [sub_add_cancel] at h; linarith
  have u := mul_le_mul (delta 0) h₁ (abs_nonneg x) hd
  have v := mul_le_mul (delta 1) h₂ (abs_nonneg y) hd
  rw [← abs_mul] at u v
  have base := box_margin f a b x y r t hx hy
  unfold affineScore at *
  linarith [(abs_le.mp u).1,(abs_le.mp v).1,(abs_le.mp (delta 2)).1]

theorem margin_support (f : V3) (a b r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∃ x y, |x-a| ≤ r ∧ |y-b| ≤ t ∧ affineScore f x y = edgeMargin f a b r t := by
  have vertex (v c s : ℝ) (hs : 0 ≤ s) :
      ∃ z, |z-c| ≤ s ∧ v*z = v*c - |v| *s := by
    rcases le_total 0 v with hv|hv
    · exact ⟨c-s,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hs],
        by rw [abs_of_nonneg hv];ring⟩
    · exact ⟨c+s,by rw [add_sub_cancel_left,abs_of_nonneg hs],
        by rw [abs_of_nonpos hv];ring⟩
  obtain ⟨x,hx,ex⟩ := vertex (f 0) a r hr
  obtain ⟨y,hy,ey⟩ := vertex (f 1) b t ht
  refine ⟨x,y,hx,hy,?_⟩
  unfold affineScore edgeMargin
  rw [ex,ey]; unfold affineScore; ring

variable {E I J : Type*} [Fintype E]
def balanced (c : E → I) (p : E → J) (f : E → V3) : Prop :=
  ∀ (C : I → V3) (X : J → V3), ∑ e, f e ⬝ᵥ (X (p e)-C (c e)) = 0

theorem balanced_blocks (c : E → I) (p : E → J) (R : I → M3) (hr : ∀ i, Proper (R i))
    (f : E → V3) (hf : balanced c p f) (x y : E → ℝ)
    (nonneg : ∀ e, 0 ≤ affineScore (R (c e) *ᵥ f e) (x e) (y e))
    (strict : ∃ e, 0 < affineScore (R (c e) *ᵥ f e) (x e) (y e)) :
    ¬∃ (C : I → V3) (X : J → V3) (z : E → ℝ), (∀ e, 0 < z e) ∧
      ∀ e, R (c e) *ᵥ (X (p e)-C (c e)) = z e • (![x e,y e,1] : V3) := by
  rintro ⟨C,X,z,hz,h⟩
  have term (e) : f e ⬝ᵥ (X (p e)-C (c e)) =
      z e * affineScore (R (c e) *ᵥ f e) (x e) (y e) := by
    rw [← proper_dot (hr (c e)),h,dotProduct_smul,smul_eq_mul]
    congr 1
    rw [vec3_dotProduct, show (![x e,y e,1] : V3) 2 = 1 from rfl,mul_one]; rfl
  have he := hf C X
  simp_rw [term] at he
  obtain ⟨e,hpos⟩ := strict
  exact (mul_pos (hz e) hpos).ne' ((sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hz i).le (nonneg i))).mp he e (mem_univ _))

theorem excluded_cell (c : E → I) (p : E → J) (R : I → M3) (hr : ∀ i, Proper (R i))
    (f g : E → V3) (hf : balanced c p f) (a b r t d : E → ℝ)
    (err : ∀ e j, |(R (c e) *ᵥ f e) j - g e j| ≤ d e) (hd : ∀ e, 0 ≤ d e)
    (m : E → ℝ)
    (hm : ∀ e, m e = edgeMargin (g e) (a e) (b e) (r e) (t e)
          - d e * (1+|a e|+r e+|b e|+t e))
    (nn : ∀ e, 0 ≤ m e) (pos : ∃ e, 0 < m e) (x y : E → ℝ)
    (hx : ∀ e, |x e-a e| ≤ r e) (hy : ∀ e, |y e-b e| ≤ t e) :
    ¬∃ (C : I → V3) (X : J → V3) (z : E → ℝ), (∀ e, 0 < z e) ∧
      ∀ e, R (c e) *ᵥ (X (p e)-C (c e)) = z e • (![x e,y e,1] : V3) := by
  have h (e) : m e ≤ affineScore (R (c e) *ᵥ f e) (x e) (y e) := by
    rw [hm]
    exact margin_cell _ _ _ _ _ _ _ _ _ (hd e) (err e) (hx e) (hy e)
  obtain ⟨j,hj⟩ := pos
  exact balanced_blocks c p R hr f hf x y (fun i => (nn i).trans (h i)) ⟨j,hj.trans_le (h j)⟩
end ObsGeom
