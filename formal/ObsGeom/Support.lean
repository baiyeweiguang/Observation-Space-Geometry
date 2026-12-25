import ObsGeom.Optimality
/-! Linear support on the paraboloid lift and an exact two-block decomposition.
The split theorem explicitly assumes attained optima in every relevant fibre. -/
noncomputable section
namespace ObsGeom
open scoped RealInnerProductSpace
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def score (y x : Y) : ℝ := ⟪y,x⟫ - ‖x‖^2/2

theorem score_identity (y x : Y) : ‖y-x‖^2 = ‖y‖^2 - 2*score y x := by
  rw [norm_sub_sq_real, score]
  ring

theorem best_support (M : Set Y) (y p : Y) :
    Best M y p ↔ p ∈ M ∧ ∀ q ∈ M, score y q ≤ score y p := by
  unfold Best
  refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun _ => ?_
  rw [score_identity, score_identity]
  constructor <;> intro h <;> linarith

/-- A fixed observation's optimality region is convex, even when M is not. -/
theorem cell_segment {M : Set Y} {p y z : Y} (hy : Best M y p) (hz : Best M z p)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : Best M (a • y + (1-a) • z) p := by
  rw [best_iff_chords] at hy hz ⊢
  refine ⟨hy.1, fun q hq => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hy.2 q hq) ha
  have h2 := mul_le_mul_of_nonneg_left (hz.2 q hq) (sub_nonneg.mpr hb)
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [inner_sub_left] at h1 h2
  linarith

/-- A common interface parameter k must maximize the sum of both profiles.
The maximizers within the two fibres may have different types. -/
theorem join_optimum {I A B : Type*} (ok : I → Prop) (L : I → A → Prop) (R : I → B → Prop)
    (f : I → A → ℝ) (g : I → B → ℝ) (F G : I → ℝ)
    (left : ∀ k, ok k → (∀ a, L k a → f k a ≤ F k) ∧ ∃ a, L k a ∧ f k a = F k)
    (right : ∀ k, ok k → (∀ b, R k b → g k b ≤ G k) ∧ ∃ b, R k b ∧ g k b = G k)
    {i : I} (hi : ok i) {x : A} (hx : L i x) {y : B} (hy : R i y) :
    (∀ k, ok k → ∀ a b, L k a → R k b → f k a + g k b ≤ f i x + g i y) ↔
    f i x = F i ∧ g i y = G i ∧ ∀ k, ok k → F k + G k ≤ F i + G i := by
  constructor
  · intro h
    have prof (k) (hk : ok k) : F k + G k ≤ f i x + g i y := by
      obtain ⟨a,ha,he⟩ := (left k hk).2
      obtain ⟨b,hb,hf⟩ := (right k hk).2
      rw [← he, ← hf]
      exact h k hk a b ha hb
    have hu := prof i hi
    have hl := (left i hi).1 x hx
    have hr := (right i hi).1 y hy
    exact ⟨by linarith, by linarith, fun k hk => (prof k hk).trans (add_le_add hl hr)⟩
  · rintro ⟨h₁,h₂,h₃⟩ k hk a b ha hb
    rw [h₁,h₂]
    exact (add_le_add ((left k hk).1 a ha) ((right k hk).1 b hb)).trans (h₃ k hk)
end ObsGeom
