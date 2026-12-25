import Profile.Core

/-! Finite slope decoding, with the support and grid properties explicit. -/
noncomputable section
namespace Profile
open Finset

theorem dual_remainder {u d μ : ℝ} (hm : 0 < μ) :
    d*u - μ*u^2/2 ≤ d^2/(2*μ) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*μ)).2
  nlinarith [sq_nonneg (d-μ*u)]

theorem slope_bound {I J : Type*} [Fintype J] [Nonempty J] (f : I → ℝ)
    (Q : J → I → ℝ) (c : J → ℝ) (a : J → I) (x : I)
    (μ δ : ℝ) (hm : 0 < μ)
    (major : ∀ j y, f y ≤ c j+Q j y)
    (touch : ∀ j, c j = f (a j)-Q j (a j))
    (near : ∃ j, ∀ y, ∃ u : ℝ, f y-Q j y ≤ f x-Q j x+δ*u-μ*u^2/2) :
    let g := ⨅ j, c j+Q j x
    0 ≤ g-f x ∧ g-f x ≤ δ^2/(2*μ) := by
  dsimp only
  constructor
  · exact sub_nonneg.mpr (le_ciInf (fun j => major j x))
  obtain ⟨j,hj⟩ := near
  obtain ⟨u,hu⟩ := hj (a j)
  have hb := cost_lower (f:=fun j => c j+Q j x) (L:=f x) (fun j => major j x)
  have hh := ciInf_le hb j
  linarith [touch j,dual_remainder (u:=u) (d:=δ) hm]

def parabola (l q c x : ℝ) := c+l*x^2/2-q*x

theorem join_parabolas (a b p q c d x : ℝ) :
    parabola a p c x+parabola b q d x = parabola (a+b) (p+q) (c+d) x := by
  unfold parabola
  ring

theorem hide_parabola {a : ℝ} (p c x : ℝ) (ha : 0 < a) :
    parabola a p c x = c-p^2/(2*a)+a/2*(x-p/a)^2 := by
  unfold parabola
  field_simp
  ring

theorem slope_lipschitz {I : Type*} (f g Q : I → ℝ) (a b : I)
    (h : ∀ y, f y-Q y ≤ f a-Q a)
    (k : ∀ y, g y-Q y ≤ g b-Q b)
    {e : ℝ} (he : ∀ y, |f y-g y| ≤ e) :
    |f a-Q a-(g b-Q b)| ≤ e :=
  abs_le.mpr ⟨by linarith [h b,abs_le.mp (he b)],by linarith [k a,abs_le.mp (he a)]⟩

theorem semiconcave_inf {U : Type*} [Nonempty U]
    (f g h : U → ℝ) (c : ℝ)
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (hb : ∀ u, f u+g u ≤ 2*h u+c) :
    iInf f + iInf g ≤ 2*iInf h+c := by
  have hc : (iInf f+iInf g-c)/2 ≤ iInf h := by
    apply le_ciInf
    intro u
    linarith [ciInf_le hf u,ciInf_le hg u,hb u]
  linarith

end Profile
