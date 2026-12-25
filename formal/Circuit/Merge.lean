import Circuit.Core
namespace Circuit
noncomputable section
variable {X Y : Type*}
open Finset

theorem add_profiles [Nonempty X] [Nonempty Y] {f : X → ℝ} {g : Y → ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g)) :
    (⨅ z : X × Y, f z.1+g z.2) = iInf f+iInf g := by
  have lo (z : X × Y) : iInf f+iInf g ≤ f z.1+g z.2 :=
    add_le_add (ciInf_le hf _) (ciInf_le hg _)
  refine le_antisymm ?_ (le_ciInf lo)
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  exact le_ciInf fun y => sub_le_iff_le_add'.mpr
    (ciInf_le (bounded (iInf f+iInf g) lo) (x,y))

theorem projection [Nonempty X] [Nonempty Y] (f : X → Y → ℝ)
    (a : ℝ) (h : ∀ x y, a≤f x y) :
    (⨅ x, ⨅ y, f x y) = ⨅ y, ⨅ x, f x y := by
  have b1 := bounded a (fun x => le_ciInf (h x))
  have b2 := bounded a (fun y => le_ciInf (fun x => h x y))
  apply le_antisymm
  · exact le_ciInf fun y => le_ciInf fun x =>
      (ciInf_le b1 x).trans (ciInf_le (bounded a (h x)) y)
  · exact le_ciInf fun x => le_ciInf fun y =>
      (ciInf_le b2 y).trans (ciInf_le (bounded a (fun x => h x y)) x)

theorem box_argmin (A p x z : ℝ) (ha : 0<A) (hx : -1≤x ∧ x≤1)
    (hz : z = max (-1) (min 1 (-p/(2*A)))) :
    (-1≤z ∧ z≤1) ∧ A*z^2+p*z ≤ A*x^2+p*x := by
  subst z
  have hl : (-1:ℝ) ≤ 1 := by norm_num
  refine ⟨⟨le_max_left _ _, max_le hl (min_le_left _ _)⟩,?_⟩
  have hp : 0 < 2*A := by positivity
  by_cases h : 1≤-p/(2*A)
  · rw [min_eq_left h,max_eq_right hl]
    have h' := (le_div_iff₀ hp).mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤-p-2*A by linarith),
      show 0≤A*(x-1)^2 by positivity]
  rw [min_eq_right (le_of_not_ge h)]
  by_cases k : -p/(2*A)≤-1
  · rw [max_eq_left k]
    have k' := (div_le_iff₀ hp).mp k
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0≤p-2*A by linarith),
      show 0≤A*(x+1)^2 by positivity]
  rw [max_eq_right (le_of_not_ge k)]
  field_simp
  nlinarith [sq_nonneg (2*A*x+p)]

theorem upper_transfer [Nonempty X] (f g : X → ℝ) (e : ℝ)
    (hf : BddBelow (Set.range f)) (h : ∀ x, f x ≤ g x ∧ g x ≤ f x+e) :
    iInf f ≤ iInf g ∧ iInf g ≤ iInf f + e := by
  have hw (x : X) := (ciInf_le hf x).trans (h x).1
  refine ⟨le_ciInf hw,sub_le_iff_le_add.mp ?_⟩
  exact le_ciInf fun x => sub_le_iff_le_add.mpr
    ((ciInf_le (bounded (iInf f) hw) x).trans (h x).2)

theorem one_sided_regret {f g : X → ℝ} {e q : ℝ}
    (h : ∀ x, f x ≤ g x ∧ g x ≤ f x+e)
    (x y : X) (near : g y ≤ g x+q) : f y ≤ f x+e+q := by
  linarith [(h x).2,(h y).1]

theorem common_error {a b c d r s : ℝ} (h : a ≤ b ∧ b ≤ a+r)
    (g : c≤d ∧ d≤c+s) : a+c≤b+d ∧ b+d≤a+c+(r+s) := by
  constructor <;> linarith

theorem shared_min_counter (x : ℝ) : (1:ℝ)/2 ≤ x^2+(x-1)^2 := by
  nlinarith [sq_nonneg (x-1/2)]

end
end Circuit
