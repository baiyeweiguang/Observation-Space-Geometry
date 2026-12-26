import OSGPath.Envelope
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set
namespace OSG.Envelope
variable {m : Type} [Fintype m]

def Selected (M : Set (m → ℝ)) (u : ℝ → m → ℝ) (v : m → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, u t ∈ M ∧ ∀ z ∈ M, loss (u t) v t ≤ loss z v t

variable {M : Set (m → ℝ)} {u : ℝ → m → ℝ} {v : m → ℝ}
theorem selected_bound (hu : Selected M u v) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let d := v ⬝ᵥ u b - v ⬝ᵥ u a
    0 ≤ d ∧ (1-b)*d ≤ loss (u a) v 1 - loss (u b) v 1 ∧
    loss (u a) v 1 - loss (u b) v 1 ≤ (1-a)*d ∧ loss (u b) v 1 ≤ loss (u a) v 1 := by
  rcases hab.eq_or_lt with e|e
  · subst b
    simp
  have A := hu a ⟨ha,hab.trans hb⟩
  have B := hu b ⟨ha.trans hab,hb⟩
  exact secant _ _ _ _ _ e hb (A.2 _ B.1) (B.2 _ A.1)

/-- Tagged Riemann--Stieltjes limit, including jumps at a tie.
No integrability assumption and no assumption on the choice of minimizer. -/
theorem stieltjes (hu : Selected M u v) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    MonotoneOn (fun t => v ⬝ᵥ u t) (Icc (0:ℝ) 1) ∧
    AntitoneOn (fun t => loss (u t) v 1) (Icc (0:ℝ) 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (t ξ : ℕ → ℝ), t 0 = a → t N = b →
      Monotone t → (∀ i < N, t (i+1) - t i ≤ δ) →
      (∀ i < N, ξ i ∈ Icc (t i) (t (i+1))) →
      |(∑ i ∈ Finset.range N, (1-ξ i)*(v ⬝ᵥ u (t (i+1))-v ⬝ᵥ u (t i))) -
        (loss (u a) v 1 - loss (u b) v 1)| < ε := by
  refine ⟨fun x hx y hy h => sub_nonneg.mp (selected_bound hu x y hx.1 h hy.2).1,
    fun x hx y hy h => (selected_bound hu x y hx.1 h hy.2).2.2.2,?_⟩
  intro ε hε
  let D := v ⬝ᵥ u b - v ⬝ᵥ u a
  have hd : 0 ≤ D := (selected_bound hu a b ha hab hb).1
  let δ := ε / (D+1)
  have hd' : 0 < D+1 := by linarith
  have hp : 0 < δ := div_pos hε hd'
  refine ⟨δ,hp,?_⟩
  intro N t ξ h0 hN ht hδ hξ
  let p := fun i => v ⬝ᵥ u (t i)
  let l := fun i => -loss (u (t i)) v 1
  let S := fun η : ℕ → ℝ => ∑ i ∈ Finset.range N, (1-η i)*(p (i+1)-p i)
  let r := fun i => t (i+1)
  have bounds (i : ℕ) (hi : i < N) := selected_bound hu (t i) (t (i+1))
    (by rw [← h0] at ha; exact ha.trans (ht (Nat.zero_le _))) (ht (Nat.le_succ _))
    ((ht hi).trans (hN.le.trans hb))
  have mp (i : ℕ) (hi : i < N) : p i ≤ p (i+1) := sub_nonneg.mp (bounds i hi).1
  have H : S t - S r ≤ δ * D := by
    have e : D = p N - p 0 := by simp [D,p,hN,h0]
    rw [e]
    exact mesh t p N δ hδ mp
  have Hl : S r ≤ S ξ := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hξ i (Finset.mem_range.mp hi)).2 _)
      (sub_nonneg.mpr (mp i (Finset.mem_range.mp hi)))
  have Hr : S ξ ≤ S t := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (sub_le_sub_left (hξ i (Finset.mem_range.mp hi)).1 _)
      (sub_nonneg.mpr (mp i (Finset.mem_range.mp hi)))
  have E : loss (u a) v 1 - loss (u b) v 1 = ∑ i ∈ Finset.range N, (l (i+1) - l i) := by
    rw [Finset.sum_range_sub]
    simp only [l,hN,h0]
    ring
  have H₁ : S r ≤ loss (u a) v 1 - loss (u b) v 1 := by
    rw [E]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [l,neg_sub_neg]
    exact (bounds i (Finset.mem_range.mp hi)).2.1
  have H₂ : loss (u a) v 1 - loss (u b) v 1 ≤ S t := by
    rw [E]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [l,neg_sub_neg]
    exact (bounds i (Finset.mem_range.mp hi)).2.2.1
  have hlt : δ * D < ε := by
    have he : δ * (D+1) = ε := div_mul_cancel₀ ε hd'.ne'
    linarith
  change |S ξ - (loss (u a) v 1 - loss (u b) v 1)| < ε
  rw [abs_lt]
  constructor <;> linarith
end OSG.Envelope
