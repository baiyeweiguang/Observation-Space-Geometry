import ObsGeom.SpectrumFraction

noncomputable section
open ObsGeom Finset
namespace OSG.Coefficients
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

def pad (e : I ↪ K) (a : I → ℝ) (k : K) : ℝ :=
  ∑ i, if e i = k then a i else 0

theorem padding (e : I ↪ K) (z : K → ℝ) (a : I → ℝ) :
    saEval (pad e a) z = saEval a (z ∘ e) := by
  unfold saEval pad
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def star (M : I → I → K → ℝ) (a b : I → ℝ) (k : K) : ℝ :=
  ∑ i, ∑ j, a i * b j * M i j k

/-- Only the basis product identities are needed. The two embedded denominator
tests are kept separate, including when both input denominators are negative. -/
theorem merge (e : I ↪ K) (z : K → ℝ) (M : I → I → K → ℝ)
    (law : ∀ i j, saEval (M i j) z = z (e i) * z (e j))
    (A B : Set (SFAtom I)) (t : ℝ) :
    (∀ a b : SFAtom I,
      (sfOn (sfPlus (star M) (pad e) a b) z ↔ sfOn a (z ∘ e) ∧ sfOn b (z ∘ e)) ∧
      (sfOn a (z ∘ e) → sfOn b (z ∘ e) →
       sfValue (sfPlus (star M) (pad e) a b) z =
        sfValue a (z ∘ e) + sfValue b (z ∘ e))) ∧
    (sfQuery (sfJoin (star M) (pad e) A B) z t ↔
      ∃ u v, sfQuery A (z ∘ e) u ∧ sfQuery B (z ∘ e) v ∧ u + v ≤ t) := by
  have h : ∀ f g, saEval (star M f g) z = saEval f (z ∘ e) * saEval g (z ∘ e) :=
    sa_product M (z ∘ e) (z ∘ e) z law
  exact ⟨fun a b => ⟨sf_plus_on _ _ _ _ h (padding e z) a b,
    sf_plus_cost _ (pad e) _ _ h (a := a) (b := b)⟩, sf_merge _ _ _ _ h (padding e z) A B t⟩

end OSG.Coefficients
