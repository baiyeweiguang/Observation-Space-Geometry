import CutRank.Rank
namespace CutRank
noncomputable section
variable {X Y Z I : Type*}

theorem saddle_bounds {f : X → Y → ℝ} {g : X → ℝ} {h : Y → ℝ}
    (x : X) (y : Y) (a : ∀ i, f i y ≤ f x y) (b : ∀ j, f x y ≤ f x j)
    (glo : ∀ i j, g i ≤ f i j) (ghi : ∀ i, ∃ j,g i=f i j)
    (hhi : ∀ i j,f i j≤h j) (hlo : ∀ j, ∃ i,h j=f i j) :
    (∀ i, g i ≤ g x) ∧ (∀ j,h y≤h j) ∧ g x = f x y ∧ h y=f x y := by
  obtain ⟨v,hv⟩ := ghi x
  obtain ⟨u,hu⟩ := hlo y
  have e := le_antisymm (glo x y) (hv.symm ▸ b v : f x y ≤ g x)
  have t : h y = f x y := by linarith [a u,hhi x y]
  exact ⟨fun i => (glo i y).trans ((a i).trans e.ge),
    fun j => t.le.trans ((b j).trans (hhi x j)),e,t⟩

theorem response_radius {μ L d h : ℝ} (hd : 0≤d) (hm : 0<μ)
    (hc : μ*d^2≤L*h*d) (hl : 0≤L*h) : d≤L*h/μ := by
  rw [le_div_iff₀ hm]
  rcases hd.eq_or_lt with ht | ht
  · rw [← ht,zero_mul]; exact hl
  exact le_of_mul_le_mul_right (by nlinarith : d*μ*d≤L*h*d) ht

theorem block_inverse_rank {A B : Type*} (P : A → A) (Q : B → B)
    (H : A → B) (G : A → B)
    (hq : Function.Injective Q) (hp : Function.Surjective P)
    (h : ∀ x, G x = Q (H (P x))) :
    ∀ y, Q y ∈ Set.range G ↔ y ∈ Set.range H := by
  intro y
  constructor
  · rintro ⟨x,he⟩
    rw [h] at he
    exact ⟨P x,hq he⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := hp x
    exact ⟨a,h a⟩

theorem gram_injective {U V W : Type*} (a : U → V) (b : V → W)
    (ha : Function.Injective a) (hb : ∀ x y, b (a x)=b (a y) → a x=a y) :
    Function.Injective (fun x => b (a x)) := fun _ _ h => ha (hb _ _ h)

theorem camera_det (a b u v : ℝ) :
    (a^2+b^2+2*(a*u+b*v)) - (a+u)^2-(b+v)^2 = -(u^2+v^2) := by ring

theorem clean_saturation (t n : ℕ) (ht : 2≤t) :
    min (3*n) (min (6*t) (2*n*t)) = min (3*n) (6*t) := by
  have h : 3*n ≤ 2*n*t := by nlinarith
  omega

theorem paired_saturation (t : ℕ) (ht : 2≤t) :
    ∃ a b : ℕ, 2*a+3*b=t := by
  by_cases h : t%2=0
  · exact ⟨t/2,0,by omega⟩
  · exact ⟨(t-3)/2,1,by omega⟩

theorem large_column {t n : ℕ} (hn : 2*t≤n) : min (3*n) (6*t) = 6*t := by omega

end
end CutRank
