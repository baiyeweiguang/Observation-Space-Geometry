import CutRank.Rank
namespace CutRank
noncomputable section
variable {I : Type*} [Fintype I]
open Finset

/-- Sign convention for the horizontal and vertical Lagrangian coordinates. -/
theorem form_block (u v s t : I → ℝ) :
    (∑ i, ((u i + v i)*((s i-t i)/2)-(s i+t i)*((u i-v i)/2))) =
    ∑ i, (s i*v i-u i*t i) := by
  apply sum_congr rfl
  intro i _
  ring

theorem positive_latent {X Y : Type*} (U : X → I → ℝ) (V : Y → I → ℝ)
    (B : (I → ℝ) → (I → ℝ) → ℝ)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (h : ∀ x y, -(B (U x) (V y)) = -∑ i,U x i*V y i)
    (a b : I → ℝ) : B a b = ∑ i,a i*b i := by
  obtain ⟨x,rfl⟩ := hu a
  obtain ⟨y,rfl⟩ := hv b
  exact neg_injective (h x y)

theorem grid_radius (x y : I → ℝ) (h : ℝ) (hh : ∀ i, |x i-y i| ≤ h) :
    (∑ i, (x i-y i)^2) ≤ Fintype.card I * h^2 := by
  calc
    _ ≤ ∑ _ : I,h^2 := by
      apply sum_le_sum
      intro i _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh i) 2
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem sample_error {a b val h L : ℝ} (hl : 0≤L)
    (x y : I → ℝ) (hh : ∀ i, |x i-y i| ≤ h) (hmin : a≤val) (hu : val≤b)
    (hc : b≤a+L*(∑ i,(x i-y i)^2)) :
    a≤val ∧ val≤a+L*(Fintype.card I*h^2) := by
  exact ⟨hmin,hu.trans (hc.trans (by gcongr; exact grid_radius x y h hh))⟩

theorem square_completion (D e s : ℝ) (hd : 0<D) :
    e*s-D*s^2 ≤ e^2/(4*D) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*D*s-e)]

theorem mixed_step {a b c d m r e : ℝ} (h : a+b-c-d ≤ -m*r^2)
    (he : 4*e < m*r^2) : a+b+4*e<c+d := by linarith

theorem squared_gap (x y : I → ℝ) :
    (∑ i, x i^2) + (∑ i,y i^2) - 2*(∑ i,x i*y i) = ∑ i,(x i-y i)^2 := by
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem rank_zero_split {X Y : Type*} (f : X → Y → ℝ) (x₀ : X) (y₀ : Y)
    (h : ∀ x y, f x y+f x₀ y₀=f x y₀+f x₀ y) :
    Nonempty (Split f Unit) := by
  refine ⟨⟨fun _ x => f x y₀, fun _ y => f x₀ y-f x₀ y₀,?_,?_⟩⟩
  · intro _ x y; linarith [h x y]
  · intro x y; exact ⟨(),by linarith [h x y]⟩

end
end CutRank
