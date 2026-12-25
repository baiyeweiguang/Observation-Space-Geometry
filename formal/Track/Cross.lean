import Track.Depth

/-! The four-corner obstruction to a small separated branch list. -/
namespace Track

theorem anchor_control {a b s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ha : a ≤ s*(1+b)) (hb : b ≤ s*(1+a)) :
    a ≤ 2*s ∧ b ≤ 2*s := by
  rcases le_total b a with h|h
  · have ht : a ≤ s*(1+a) := ha.trans (mul_le_mul_of_nonneg_left (by linarith) hs)
    have hu : a ≤ 2*s := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ a by linarith)]
    exact ⟨hu,h.trans hu⟩
  · have ht : b ≤ s*(1+b) := hb.trans (mul_le_mul_of_nonneg_left (by linarith) hs)
    have hu : b ≤ 2*s := by
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ b by linarith)]
    exact ⟨h.trans hu,hu⟩

theorem anchor_norm {a b h s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ 2*s) (h2 : b ≤ 2*s) (hh : h^2 = a^2 + b^2) : h ≤ 3*s := by
  have hs : 0 ≤ s := by linarith
  by_contra! hn
  nlinarith [sq_le_sq' (show -(2*s) ≤ a by linarith) h1,
    sq_le_sq' (show -(2*s) ≤ b by linarith) h2]

theorem projected_ray {s h L p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hh : h ≤ 3*s) (hl : 1 ≤ L)
    (hp : L*p ≤ h+s*(L+h)) : p ≤ (11/2)*s := by
  apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hh hs, mul_le_mul_of_nonneg_right hl hs]

theorem chord_control {d p s : ℝ} (hs : 0 ≤ s) (h : d ≤ 2)
    (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hsmall : s ≤ 1/2 → p ≤ (11/2)*s)
    (hproj : d^2 ≤ 2*p^2) :
    d^2 ≤ 64*s^2 := by
  rcases le_total s (1/2) with h'|h'
  · nlinarith [sq_le_sq' (show -(11/2*s) ≤ p by linarith) (hsmall h')]
  · nlinarith

theorem unit_chord {t d p : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : d^2 = 2*(1-t)) (hp : p^2 = 1-t^2) :
    d^2 ≤ 2*p^2 := by
  nlinarith

theorem four_corners (x y u v : ℝ) :
    (x+u)+(y+v) = (x+v)+(y+u) := by ring

theorem shared_diameter {x y u v d eps : ℝ}
    (ha : x+u ≤ eps) (hb : y+v ≤ eps)
    (hc : d^2/64 - eps ≤ x+v) (hd : d^2/64 - eps ≤ y+u) :
    d^2 ≤ 128*eps := by
  linarith

theorem shared_upper_diameter {x y u v d eps : ℝ}
    (ha : x+u ≤ eps) (hb : y+v ≤ eps)
    (hc : d^2/64 ≤ x+v) (hd : d^2/64 ≤ y+u) :
    d^2 ≤ 64*eps := by
  linarith

/-- Any separated approximate envelope needs at least as many labels as
a packing of the underlying diagonal family. -/
theorem packing_lower {S J : Type*} [Fintype S] [Fintype J]
    (C R : J → S → ℝ) (d : S → S → ℝ) (eps : ℝ)
    (winner : S → J)
    (diag : ∀ s, C (winner s) s + R (winner s) s ≤ eps)
    (cross : ∀ j s t, d s t ^ 2/64 - eps ≤ C j s + R j t)
    (symm : ∀ s t, d s t = d t s)
    (sep : ∀ s t, s ≠ t → 128*eps < d s t ^ 2) :
    Fintype.card S ≤ Fintype.card J := by
  apply Fintype.card_le_of_injective winner
  intro s t he
  by_contra hn
  have h1 := diag t
  rw [← he] at h1
  have h2 := cross (winner s) t s
  rw [symm t s] at h2
  exact (not_le_of_gt (sep s t hn))
    (shared_diameter (diag s) h1 (cross (winner s) s t) h2)

end Track
