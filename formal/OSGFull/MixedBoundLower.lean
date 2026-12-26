import OSGFull.MixedBoundMVT
import OSGFull.MixedBoundPatch
import OSGFull.MixedBoundLattice
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

theorem crossed (K : X × Y → ℝ) (x : X) (y : Y)
    (P : Coord r →L[ℝ] X) (Q : Coord r →L[ℝ] Y) (δ : ℝ)
    (h : ∀ u ∈ Metric.closedBall (0 : Coord r) δ, ∀ v ∈ Metric.closedBall (0 : Coord r) δ,
      ContDiffAt ℝ 2 K (x + P u,y + Q v) ∧
      ∀ d, mixed K (x + P u,y + Q v) (P d) (Q d) ≤ -(‖d‖ ^ 2) / 2)
    (u v : Coord r) (hu : u ∈ Metric.closedBall (0 : Coord r) δ)
    (hv : v ∈ Metric.closedBall (0 : Coord r) δ) :
    K (x + P u,y + Q u) + K (x + P v,y + Q v) + ‖v - u‖ ^ 2 / 2 ≤
      K (x + P u,y + Q v) + K (x + P v,y + Q u) := by
  have hp : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 2 K (x + P u + s • P (v-u),y + Q u + t • Q (v-u)) ∧
      ∀ d, mixed K (x + P u + s • P (v-u),y + Q u + t • Q (v-u)) (P d) (Q d) ≤
        -(‖d‖ ^ 2) / 2 := by
    intro s hs t ht
    have hm {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) := (convex_closedBall (0:Coord r) δ).add_smul_sub_mem hu hv hl
    simpa only [map_add,map_smul,add_assoc] using h _ (hm hs) _ (hm ht)
  obtain ⟨s,hs,t,ht,he⟩ := rectangle K (x + P u) (P (v-u)) (y + Q u) (Q (v-u))
    (fun s hs t ht => (hp s hs t ht).1)
  have hle := he.le.trans ((hp s hs t ht).2 (v-u))
  rw [map_sub,map_sub,add_assoc x,add_assoc y,add_sub_cancel,add_sub_cancel] at hle
  linarith

theorem lower [FiniteDimensional ℝ Y] (K : X × Y → ℝ) (x : X) (y : Y)
    (h : ContDiffAt ℝ 2 K (x,y)) (hr : r ≤ order K (x,y))
    (S : Set X) (T : Set Y) (hs : S ∈ 𝓝 x) (ht : T ∈ 𝓝 y) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∀ g : S → T → ℝ,
      CutRank.Split g (Fin m) → (∀ u v, |g u v - K (u,v)| ≤ ε) →
      c * (Real.sqrt ε)⁻¹ ^ r ≤ (m:ℝ) := by
  obtain ⟨P,Q,δ,hδ,hp⟩ := patch K x y h hr S T hs ht
  refine ⟨(δ / 4)^r,by positivity,?_⟩
  intro ε hε m g d hd
  apply cardinality r m δ ε hδ hε
  intro n p hmem hsep
  let A (i : Fin r → Fin n) : S := ⟨x + P (p i),(hp _ (hmem i) _ (hmem i)).1.1⟩
  let B (i : Fin r → Fin n) : T := ⟨y + Q (p i),(hp _ (hmem i) _ (hmem i)).1.2⟩
  rw [← Fintype.card_fin m]
  apply CutRank.swap_rank (f := fun (u : S) (v : T) => K (u,v)) d hd A B
  intro i j hij
  have hgap := crossed K x y P Q δ (fun u hu v hv => (hp u hu v hv).2)
    (p i) (p j) (hmem i) (hmem j)
  have he := pow_le_pow_left₀ (by positivity) (hsep i j hij) 2
  rw [mul_pow,Real.sq_sqrt hε.le] at he
  exact lt_of_lt_of_le (add_lt_add_right (by linarith : 4 * ε < ‖p j - p i‖ ^ 2 / 2) _) hgap

end OSG.MixedBound
