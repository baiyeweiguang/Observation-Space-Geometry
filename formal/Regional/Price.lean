import Regional.Core

/-! Sign transfer from approximate extremal residuals, and a local quadratic
certificate. No combinatorial price search is imported or postulated. -/
noncomputable section
namespace Regional
variable {I : Type*}

def surplus (v p sign : ℝ) := sign*v-1-sign*p

theorem near_extreme (a t p s : I → ℝ) (i : I) (h : ∀ j, |a j-t j| ≤ 1/2)
    (hs : s i=1 ∨ s i = -1)
    (h0 : 0 ≤ surplus (t i) (p i) (s i))
    (hmax : ∀ j, ∀ b : ℝ, b = 1 ∨ b = -1 →
       surplus (t j) (p j) b ≤ surplus (t i) (p i) (s i)) :
    1/2 ≤ s i*(a i-p i) ∧ ∀ j, |a j-p j| ≤ s i*(a i-p i)+1 := by
  unfold surplus at hmax h0
  have ht : s i*(t i-p i)-1/2 ≤ s i*(a i-p i) := by
    rcases hs with g|g <;> rw [g] <;> linarith [abs_le.mp (h i)]
  refine ⟨by linarith only [ht,h0],?_⟩
  intro j
  have u := hmax j 1 (Or.inl rfl)
  have v := hmax j (-1) (Or.inr rfl)
  obtain ⟨h1,h2⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem price_accuracy {a t x : ℝ} (h : |a-t| ≤ 1/2)
    (u : t-1 ≤ x) (v : -t-1 ≤ -x) :
    |x-a| ≤ 3/2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem upper_price {a x h : ℝ} (hp : 0 < h) (he : |x-a| ≤ 3/2) :
    a*h ≤ (x+3/2)*h ∧ (x+3/2)*h ≤ a*h+3*h := by
  obtain ⟨h1,h2⟩ := abs_le.mp he
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem shared_minplus {A B C : Type*} [Nonempty B] (f : A → B → ℝ) (g : B → C → ℝ)
    (u : A) (v : C) (hf : ∀ j, 0 ≤ f u j) (hg : ∀ j, 0 ≤ g j v)
    {z : ℝ} (win : ∃ j, z = f u j + g j v) (lo : ∀ j, z ≤ f u j + g j v) :
    z = ⨅ j, f u j+g j v := by
  obtain ⟨j,h⟩ := win
  exact le_antisymm (le_ciInf lo)
    ((trial (fun i => add_nonneg (hf i) (hg i)) j).trans h.ge)

theorem quadratic_block {h : ℝ} (hp : 0 < h) (a b x : ℝ) :
    a + b*x + h*x^2/2 = a-b^2/(2*h)+h/2*(x+b/h)^2 := by
  field_simp
  ring

theorem quadratic_hidden {h : ℝ} (hp : 0 < h) (a b : ℝ)
    (f : I → ℝ) (x : I → ℝ) (hf : NN f) {e : ℝ}
    (err : ∀ i, |f i-(a+b*x i+h*(x i)^2/2)| ≤ e)
    (inside : ∃ i, x i = -b/h) :
    |iInf f-(a-b^2/(2*h))| ≤ e := by
  obtain ⟨j,hj⟩ := inside
  letI : Nonempty I := ⟨j⟩
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply le_ciInf
    intro i
    have lo := (abs_le.mp (err i)).1
    rw [quadratic_block hp] at lo
    linarith only [lo, mul_nonneg (show 0 ≤ h/2 by linarith) (sq_nonneg (x i+b/h))]
  have hi := (abs_le.mp (err j)).2
  rw [quadratic_block hp,hj,neg_div,neg_add_cancel] at hi
  linarith only [hi,trial hf j]

theorem second_order_chain (h₁ h₂ v a b c : ℝ) (h : h₁+h₂*v = 0) :
    a + 3*(h₁+h₂*v)*b+c*0 = a := by rw [h]; ring

theorem fixed_error_sum {a e lo hi : ℝ} (x : ℝ) (hx : |a-x| ≤ e)
    (hl : lo ≤ x-e) (hu : x+e ≤ hi) : lo ≤ a ∧ a ≤ hi := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  constructor <;> linarith

end Regional
