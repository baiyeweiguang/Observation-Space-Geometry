import OSGFull.OrderManyHigh
open Matrix ObsGeom Finset OSG.Many
open OSG.Harmonics (Pose)
noncomputable section
namespace OSG.OrderMany
variable {ι : Type} {r : ℕ}

def per_camera [DecidableEq ι] (F : (ι → View) → ℝ) : Prop :=
  ∀ a k, A2 (fun z => F (vary a k z))

theorem all_terms [DecidableEq ι] (j : Fin r → ι) (hj : Function.Injective j)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) (a : ι → View) (k : ι) : terms a k j := by
  rcases hr with rfl | rfl | rfl
  · exact order_one a k j
  · exact order_two a k j hj
  · exact order_three a k j hj

variable [Fintype ι] [LinearOrder ι]

def den (j : Fin r → ι) (a : ι → View) := D (selected (axes a) j)
def num (j : Fin r → ι) (a : ι → View) :=
  numerator (selected (axes a) j) (offsets a ∘ j) (weight ∘ a) (point ∘ a)

theorem total_order (j : Fin r → ι) (a : ι → View) (k : ι) (ht : terms a k j) :
    A2 (fun z => num j (vary a k z)) := by
  change A2 (fun z =>
    (∑ i, weight (a i) * normal (block a k j z) (diff a k j i z)) +
    (W (weight ∘ a))⁻¹ * ∑ i, ∑ l, if i < l then weight (a i)*weight (a l)*
      tangential (block a k j z) (p a k i z - p a k l z) else 0)
  apply A2.add
  · apply A2.sum
    intro i
    exact (ht.2.1 i).scale _
  · apply A2.scale
    apply A2.sum
    intro i
    apply A2.sum
    intro l
    by_cases h : i < l
    · simp only [if_pos h]
      exact (ht.2.2 i l).scale _
    · simp only [if_neg h]
      exact A2.const _

theorem uniform (j : Fin r → ι) (hj : Function.Injective j)
    (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    per_camera (den j) ∧ per_camera (num j) ∧
    (∀ i, per_camera (fun a => weight (a i) * normal (selected (axes a) j)
      (discrepancy (selected (axes a) j) (offsets a ∘ j) (point (a i))))) ∧
    (∀ i l, per_camera (fun a => (W (weight ∘ a))⁻¹ * (weight (a i) * weight (a l) *
      tangential (selected (axes a) j) (point (a i)-point (a l))))) := by
  have h := all_terms j hj hr
  refine ⟨fun a k => (h a k).1, fun a k => total_order j a k (h a k),
    fun i a k => ?_,fun i l a k => ?_⟩
  · exact ((h a k).2.1 i).scale (weight (a i))
  · exact (((h a k).2.2 i l).scale (weight (a i)*weight (a l))).scale (W (weight ∘ a))⁻¹

theorem basis_order [Nonempty ι] (a : ι → View) (j : Fin r → ι) (hj : basis (axes a) j) :
    per_camera (den j) ∧ per_camera (num j) := by
  have hs := sizes a
  rw [hj.2.2,Fintype.card_fin] at hs
  exact ⟨(uniform j hj.1 hs).1,(uniform j hj.1 hs).2.1⟩

end OSG.OrderMany
