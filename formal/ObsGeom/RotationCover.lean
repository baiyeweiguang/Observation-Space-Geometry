import ObsGeom.PriceSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
/-! Scalar perturbation of a normalized image under a nearby rotation.
The original depth cancels before estimating the perturbation. -/
noncomputable section
namespace ObsGeom
open Finset Matrix
variable {T X : Type*} [Fintype T]

theorem depth_cancels (x z a c : ℝ) (hz : 0 < z) (hc : 0 < 1+c) :
    0 < z*(1+c) ∧ z*(x+a)/(z*(1+c)) = (x+a)/(1+c) := by
  exact ⟨mul_pos hz hc,mul_div_mul_left _ _ hz.ne'⟩

theorem box_rotation (x a c M r : ℝ) (hx : |x| ≤ M) (ha : |a| ≤ r)
    (hc : |c| ≤ r) (small : r < 1) :
    0 < 1+c ∧ |(x+a)/(1+c)-x| ≤ r*(1+M)/(1-r) := by
  have he : 1-r ≤ 1+c := by linarith [(abs_le.mp hc).1]
  have hpos : 0 < 1+c := by linarith
  have hr : 0 ≤ r := (abs_nonneg _).trans ha
  have h : |a-x*c| ≤ r*(1+M) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hx hc (abs_nonneg c) ((abs_nonneg x).trans hx)]
  refine ⟨hpos,?_⟩
  rw [div_sub' hpos.ne',show x+a-(1+c)*x=a-x*c by ring,abs_div,abs_of_pos hpos]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (by linarith) he

theorem row_perturb (a b c x y M δ : ℝ) (ha : |a| ≤ δ) (hb : |b| ≤ δ)
    (hc : |c| ≤ δ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |a*x+b*y+c| ≤ δ*(2*M+1) := by
  have hd := (abs_nonneg a).trans ha
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul ha hx (abs_nonneg x) hd,mul_le_mul hb hy (abs_nonneg y) hd]

theorem rounded_cost (x y u r : T → ℝ) (B a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (bound : ∀ j, |x j-y j| ≤ B)
    (move : ∀ j, |u j-x j| ≤ a)
    (box : ∀ j, |u j-y j| ≤ r j ∧ r j ≤ |u j-y j|+η) :
    ∑ j, (r j)^2 ≤ (∑ j, (x j-y j)^2) + Fintype.card T * (2*B*(a+η)+(a+η)^2) := by
  have one (j : T) : r j ^2 ≤ (x j-y j)^2 + (2*B*(a+η)+(a+η)^2) := by
    have hu : r j ≤ |x j-y j| + (a+η) := by
      linarith [(box j).2, abs_sub_le (u j) (x j) (y j),move j]
    have hr := (abs_nonneg _).trans (box j).1
    have hq := pow_le_pow_left₀ hr hu 2
    nlinarith [sq_abs (x j-y j),mul_le_mul_of_nonneg_right (bound j) (add_nonneg ha hη)]
  have h := sum_le_sum (s:=univ) (fun j _ => one j)
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add] using h

theorem bracket_cover {A : Type*} (f : X → ℝ) (g : A → ℝ) {d U Δ B : ℝ}
    (infimum : IsGLB (Set.range f) d) (minimum : IsLeast (Set.range g) U)
    (good : d < B) (sound : ∀ a, ∃ x, f x ≤ g a)
    (cover : ∀ x, f x < B → ∃ a, g a ≤ f x + Δ) : U-Δ ≤ d ∧ d ≤ U := by
  constructor
  · by_contra! hn
    obtain ⟨_,⟨x,rfl⟩,_,he⟩ := infimum.exists_between (lt_min good hn)
    obtain ⟨a,ha⟩ := cover x (lt_of_lt_of_le he (min_le_left _ _))
    have hu : U ≤ g a := minimum.2 ⟨a,rfl⟩
    linarith [lt_of_lt_of_le he (min_le_right _ _)]
  · obtain ⟨a,rfl⟩ := minimum.1
    obtain ⟨x,hx⟩ := sound a
    exact le_trans (infimum.1 ⟨x,rfl⟩) hx
end ObsGeom
