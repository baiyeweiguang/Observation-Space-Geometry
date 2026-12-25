import Coupled.Pins
import Coupled.Gram

/-! Exact strict sublevel queries on a finite observation graph, with a
common hidden state. No assumption of attainment of the graph minimum. -/
noncomputable section
namespace Coupled
open Finset
variable {I : Type*} [Fintype I]

theorem loss_nonneg {M : ℝ} (hM : 0 ≤ M) (u v x y z : ℝ) :
    0 ≤ loss M u v x y z := by
  unfold loss
  split
  · apply le_min hM
    unfold sq2
    positivity
  exact hM

theorem graph_cut {M t : ℝ} (hM : 0 ≤ M) (ht : t ≤ M)
    (u v x y z : I → ℝ) :
    (∑ i, loss M (u i) (v i) (x i) (y i) (z i)) < t ↔
      (∀ i, 0 < z i) ∧
        (∑ i, sq2 (x i/z i-u i) (y i/z i-v i)) < t := by
  constructor
  · intro h
    have hi (i : I) :
        loss M (u i) (v i) (x i) (y i) (z i) < M :=
      lt_of_le_of_lt (single_le_sum
        (f := fun j => loss M (u j) (v j) (x j) (y j) (z j))
        (fun j _ => loss_nonneg hM _ _ _ _ _) (mem_univ i)) (h.trans_le ht)
    have hz (i : I) : 0 < z i := by
      by_contra h0
      have hh := hi i
      rw [loss,if_neg h0] at hh
      exact lt_irrefl _ hh
    refine ⟨hz,?_⟩
    suffices he : (∑ i, sq2 (x i/z i-u i) (y i/z i-v i)) =
        ∑ i, loss M (u i) (v i) (x i) (y i) (z i) by rw [he]; exact h
    apply sum_congr rfl
    intro i _
    have hh := hi i
    rw [loss,if_pos (hz i)] at hh ⊢
    have hl := (min_lt_iff.mp hh).resolve_left (lt_irrefl M)
    exact (min_eq_right hl.le).symm
  rintro ⟨h,hf⟩
  apply lt_of_le_of_lt _ hf
  apply sum_le_sum
  intro i _
  rw [loss,if_pos (h i)]
  exact min_le_right _ _

theorem label_cut {M t : ℝ} (hM : 0 ≤ M) (u v x y z : I → ℝ) :
    (∑ i, loss M (u i) (v i) (x i) (y i) (z i)) < t ↔
    ∃ a : I → Label, (∑ i, cost M (u i) (v i) (a i) (x i) (y i) (z i)) < t := by
  constructor
  · intro h
    choose a ha using (fun i => (atom_minimum hM (u i) (v i) (x i) (y i) (z i)).2)
    refine ⟨a,?_⟩
    simp_rw [← ha]
    exact h
  rintro ⟨a,ha⟩
  apply lt_of_le_of_lt _ ha
  exact sum_le_sum (fun i _ => (atom_minimum hM (u i) (v i) (x i) (y i) (z i)).1 (a i))

theorem hidden_graph_cut {S : Type*} {M t : ℝ} (hM : 0 ≤ M) (ht : t ≤ M)
    (u v : I → ℝ) (x y z : S → I → ℝ) :
    (∃ s, (∀ i, 0 < z s i) ∧
      (∑ i, sq2 (x s i/z s i-u i) (y s i/z s i-v i)) < t) ↔
    ∃ (a : I → Label) (s : S),
      (∑ i, cost M (u i) (v i) (a i) (x s i) (y s i) (z s i)) < t := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨a,ha⟩ := (label_cut hM u v (x s) (y s) (z s)).mp
      ((graph_cut hM ht u v (x s) (y s) (z s)).mpr hs)
    exact ⟨a,s,ha⟩
  rintro ⟨a,s,ha⟩
  exact ⟨s,(graph_cut hM ht u v (x s) (y s) (z s)).mp
    ((label_cut hM u v (x s) (y s) (z s)).mpr ⟨a,ha⟩)⟩

theorem eliminate_cut {t a : ℝ} (ha : 0 < a) (Q : I → I → ℝ) (b x : I → ℝ) :
    (∃ u, augmented Q a b x u < t) ↔ form (reduced Q a b) x < t := by
  constructor
  · rintro ⟨u,h⟩
    exact lt_of_le_of_lt (schur_le Q ha b x u) h
  intro h
  exact ⟨-(dotF b x/a), by rw [schur_winner Q ha]; exact h⟩

theorem clipped_sum {M : ℝ} (hM : 0 ≤ M) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min M (min M x+min M y) = min M (x+y) := by
  rcases le_total M x with h|h
  · rw [min_eq_left h, min_eq_left (show M ≤ x+y by linarith)]
    exact min_eq_left (le_add_of_nonneg_right (le_min hM hy))
  rw [min_eq_right h]
  rcases le_total M y with g|g
  · rw [min_eq_left g,min_eq_left (show M ≤ x+y by linarith)]
    exact min_eq_left (by linarith)
  rw [min_eq_right g]

end Coupled
