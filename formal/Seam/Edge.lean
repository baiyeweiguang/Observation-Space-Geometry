import Seam.Anchor
/-! The single-wall rule, potential reconstruction, and the first-order obstruction. -/
noncomputable section
namespace Seam

theorem min_abs (a b : ℝ) :
    min a b = (a+b)/2 - |a-b|/2 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  rw [min_eq_right h,abs_of_nonneg (by linarith : 0 ≤ a-b)]
  ring

theorem paired_unique {a b c d x : ℝ} (hx : x ≠ 0)
    (hp : a+b*x=c+d*x) (hm : a-b*x=c-d*x) : a=c ∧ b=d := by
  have h : (b-d)*x=0 := by linarith
  exact ⟨by linarith, sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx)⟩

theorem mixed_needed (x y : ℝ) :
    let f := fun a b : ℝ => -a-b+a*b
    f x y-f x (-y)-f (-x) y+f (-x) (-y)=4*x*y := by
  dsimp
  ring

theorem potential_unique {V : Type*} (edge : V → V → Prop) (o : V)
    (reach : ∀ P : V → Prop, P o → (∀ i j, edge i j → P i → P j) → ∀ v, P v)
    (f g : V → ℝ) (base : f o=g o)
    (diff : ∀ i j, edge i j → f j-f i=g j-g i) : ∀ v, f v=g v := by
  apply reach (fun v => f v=g v) base
  intro i j h hi
  linarith [diff i j h]

theorem compatible_pair {V : Type*} (edge : V → V → Prop) (o : V)
    (reach : ∀ P : V → Prop, P o → (∀ i j, edge i j → P i → P j) → ∀ v, P v)
    (f h : V → ℝ) (jump : ∀ i j, edge i j → f j-f i=h j-h i) :
    ∃ a, ∀ v, f v=a+h v := by
  refine ⟨f o-h o,?_⟩
  exact potential_unique edge o reach f (fun v => f o-h o+h v) (by ring)
    (fun i j e => by linarith [jump i j e])

def fan (x y : ℝ) := min 0 (min x y)

theorem y_identity (x y : ℝ) :
    fan x y = min (min 0 x) y := by
  rw [fan,min_assoc]

theorem odd_fan_obstruction (a b : ℝ) :
    ¬ ∀ x y, fan x y-fan (-x) (-y) = a*x+b*y := by
  intro h
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  norm_num [fan,min_def] at h1 h2 h3
  linarith

theorem even_correction {u : ℝ → ℝ → ℝ} {a b : ℝ}
    (he : ∀ x y, u x y=u (-x) (-y)) :
    ¬ ∀ x y, fan x y = a*x+b*y+u x y := by
  intro h
  apply odd_fan_obstruction (2*a) (2*b)
  intro x y
  rw [h,h,he x y]
  ring

theorem min_rigidity {x y : ℝ} (h : min x y + min (-x) (-y) = 0) : x=y := by
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy,min_eq_right (neg_le_neg hxy)] at h
    linarith
  rw [min_eq_right hxy,min_eq_left (neg_le_neg hxy)] at h
  linarith

end Seam
