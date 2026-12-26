import OSGFull.ManyHigh
import OSGFull.ManyLow
open Matrix ObsGeom Finset
noncomputable section
namespace OSG.Many

variable {I : Type} [DecidableEq I] {r : ℕ}
def local_four (f : (I → View) → ℝ) :=
  ∃ s : Finset I, s.card ≤ 4 ∧ ∀ a b : I → View, (∀ i ∈ s, a i = b i) → f a = f b

theorem normal_support (j : Fin r → I) (i : I) (hr : r ≤ 3) :
    local_four (fun a => weight (a i) * normal (selected (axes a) j)
      (discrepancy (selected (axes a) j) (offsets a ∘ j) (point (a i)))) := by
  let s := univ.image j
  have hs : s.card ≤ r := card_image_le.trans (by simp)
  refine ⟨insert i s,(card_insert_le _ _).trans (by omega),fun a b h => ?_⟩
  have he : a ∘ j = b ∘ j := funext fun k => h _ (by simp [s])
  change weight (a i) * normal (axes (a ∘ j))
    (discrepancy (axes (a ∘ j)) (offsets (a ∘ j)) (point (a i))) =
    weight (b i) * normal (axes (b ∘ j))
    (discrepancy (axes (b ∘ j)) (offsets (b ∘ j)) (point (b i)))
  rw [he,h i (by simp)]

theorem tangent_support (j : Fin r → I) (i k : I) (hr : r ≤ 3) :
    local_four (fun a => weight (a i)*weight (a k)*
      tangential (selected (axes a) j) (point (a i)-point (a k))) := by
  by_cases h3 : r = 3
  · subst r
    refine ⟨∅,by simp,fun a b _ => ?_⟩
    simp only [(rank_three _ 0 _).2.2,mul_zero]
  let s := univ.image j
  have hs : s.card ≤ r := card_image_le.trans (by simp)
  have hi := card_insert_le i s
  refine ⟨insert k (insert i s),(card_insert_le _ _).trans (by omega),fun a b h => ?_⟩
  have he : a ∘ j = b ∘ j := funext fun l => h _ (by simp [s])
  change weight (a i)*weight (a k)*tangential (axes (a ∘ j)) (point (a i)-point (a k)) =
    weight (b i)*weight (b k)*tangential (axes (b ∘ j)) (point (b i)-point (b k))
  rw [he,h i (by simp),h k (by simp)]

omit [DecidableEq I] in
theorem single_test [Fintype I] (a : I → View) (j : Fin r → I) (hj : basis (axes a) j)
    (p : V3) :
    test a ↔ physical a (solve (selected (axes a) j) (offsets a ∘ j) p) := by
  constructor
  · intro h
    rw [realizing,recover _ _ _ hj h]
    exact solves _ _ _ (gram_pos _ (hj.2.1.trans hj.2.2))
  · exact fun h => (criterion a).mpr ⟨_,h⟩

end OSG.Many
