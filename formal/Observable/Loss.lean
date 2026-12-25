import Observable.Access
namespace Observable
noncomputable section
open Finset
variable {X P I : Type*}

theorem cone_floor (m L : ℝ) (h : 0≤m) : max 0 (m-L*0)=m := by
  rw [mul_zero,sub_zero,max_eq_right h]

theorem cone_below {m f g d L : ℝ} (hg : 0≤g) (hm : m≤f)
    (h : f≤g+L*d) : max 0 (m-L*d)≤g := by
  exact max_le hg (by linarith)

theorem cone_transport {m a b e L : ℝ} (h : a≤b+e) (hl : 0≤L) (he : 0≤e) :
    max 0 (m-L*b) ≤ max 0 (m-L*a)+L*e := by
  have h1 := le_max_left (0:ℝ) (m-L*a)
  have h2 := le_max_right (0:ℝ) (m-L*a)
  have h3 := mul_le_mul_of_nonneg_left h hl
  apply max_le <;> nlinarith

theorem sup_cone (p : X → P) (d : P → P → ℝ) (m f a : X → ℝ) (L : ℝ)
    (h0 : ∀ x, d (p x) (p x)=0) (hm : ∀ x, m x≤f x) (hn : ∀ x,0≤m x)
    (hf : ∀ x y, f x≤f y+L*d (p y) (p x))
    (lb : ∀ x y,max 0 (m x-L*d (p y) (p x))≤a y)
    (ub : ∀ y z,(∀ x,max 0 (m x-L*d (p y) (p x))≤z) → a y≤z) :
    ∀ y,m y≤a y ∧ a y≤f y := by
  intro y
  constructor
  · simpa only [h0,cone_floor _ _ (hn y)] using lb y y
  · apply ub
    intro x
    exact cone_below ((hn y).trans (hm y)) (hm x) (hf x y)

theorem root_step {i j u v a b e : ℝ} (hi : 0≤i) (hu : 0≤u) (hv : 0≤v)
    (hb : 0≤b) (he : 0≤e) (h : i≤j) (k : u≤v+e)
    (l : a^2≤i^2+u^2) (r : j^2+v^2≤b^2) : a≤b+e := by
  have g : v≤b := by nlinarith [sq_nonneg j]
  have t : i^2≤j^2 := by nlinarith
  have w : u^2≤(v+e)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right g he]

theorem epsilon_reverse {a b d : ℝ} (h : ∀ e : ℝ,0<e → a≤b+d+e) : a≤b+d := by
  by_contra! hb
  linarith [h ((a-(b+d))/2) (by linarith)]

theorem reverse_schedule (n : ℕ) (v d : ℕ → ℝ)
    (h : ∀ j,j<n → v j≤v (j+1)+d j) :
    v 0≤ v n + ∑ j ∈ range n,d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih (fun j hj => h j (by omega)),h n (by omega)]

theorem excess_sse {a b d : ℝ} (ha : 0≤a) (h : a≤b+d) :
    a^2-b^2≤2*b*d+d^2 := by nlinarith

theorem rss_sensitivity [Fintype I] (dy L z : I → ℝ)
    (h : ∀ i,(dy i)^2≤(L i)^2*(z i)^2) :
    ∑ i,(dy i)^2 ≤ ∑ i,(L i*z i)^2 := by
  apply sum_le_sum
  intro i _
  rw [mul_pow]
  exact h i

end
end Observable
