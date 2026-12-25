import CutRank.Rank
namespace CutRank
noncomputable section
variable {I X Y Z : Type*}
open Finset

theorem cross_factors [Fintype I] (f : I → X → Y → ℝ) (s : ∀ i, Split (f i) Z) :
    Nonempty (Split (fun x y => ∑ i, f i x y) (I → Z)) := by
  refine ⟨⟨fun j x => ∑ i,(s i).left (j i) x, fun j y => ∑ i,(s i).right (j i) y,?_,?_⟩⟩
  · intro j x y
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => (s i).upper (j i) x y)
  · intro x y
    choose j hj using fun i => (s i).hit x y
    refine ⟨j,?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hj i)

theorem matched_error [Fintype I] (a b w : I → ℝ) (e : ℝ)
    (h : ∀ i, a i≤b i ∧ b i≤a i+w i*e) :
    (∑ i,a i) ≤ (∑ i,b i) ∧ (∑ i,b i)≤(∑ i,a i)+(∑ i,w i)*e := by
  constructor
  · exact sum_le_sum fun i _ => (h i).1
  · rw [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => (h i).2

theorem discard_mass [Fintype I] (a w : I → ℝ) (M : ℝ) (h : ∀ i,0≤a i ∧ a i≤M*w i) :
    0≤∑ i,a i ∧ (∑ i, a i)≤M*∑ i,w i := by
  constructor
  · exact sum_nonneg (fun i _ => (h i).1)
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (h i).2

theorem cover_split (f : X → Y → ℝ) (u : Z → X → ℝ) (v : Z → Y → ℝ)
    (g : X → Y → ℝ) (e : ℝ)
    (lo : ∀ x y z,f x y≤u z x+v z y)
    (hi : ∀ x y, ∃ z, u z x+v z y≤f x y+e)
    (gl : ∀ z x y, g x y≤u z x+v z y)
    (gh : ∀ x y,∃ z,g x y=u z x+v z y) :
    Nonempty (Split g Z) ∧ ∀ x y, f x y≤g x y ∧ g x y≤f x y+e := by
  refine ⟨⟨⟨u,v,gl,gh⟩⟩,?_⟩
  intro x y
  obtain ⟨a,ha⟩ := gh x y
  obtain ⟨b,hb⟩ := hi x y
  exact ⟨(lo x y a).trans ha.ge,(gl b x y).trans hb⟩

theorem schur_identity {a b d e : ℝ} (he : 0<e) :
    (a-d*b/e)*e = a*e-d*b := by field_simp

theorem regret {f g : X → ℝ} {e q : ℝ} (h : ∀ x,f x≤g x ∧ g x≤f x+e)
    (x y : X) (near : g y≤g x+q) : f y≤f x+e+q := by
  linarith [(h x).2,(h y).1]

end
end CutRank
