import OSGFull.MixedBoundBase
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


abbrev DOF := Fin 2 × Fin 3
abbrev Camera := DOF → ℝ
abbrev Pose (I : Type) := I → Camera
abbrev Boxes (I : Type) := I → Set Camera

def box (S : Boxes I) : Set (Pose I) := {x | ∀ i, x i ∈ S i}

structure Windows (S : Boxes I) : Prop where
  compact : ∀ i, IsCompact (S i)
  convex : ∀ i, Convex ℝ (S i)
  nonempty : ∀ i, (S i).Nonempty

structure Assembly {A B : Type} (S : Boxes I) (s : Finset I) (w : A → B → Pose I) : Prop where
  inside : ∀ x y, w x y ∈ box S
  left : ∀ x y y' i, i ∈ s → w x y i = w x y' i
  right : ∀ x x' y i, i ∉ s → w x y i = w x' y i

def Cut (K : Pose I → ℝ) (S : Boxes I) (s : Finset I) (J : Type) (α β : ℝ) : Prop :=
  ∀ (A B : Type) (w : A → B → Pose I), Assembly S s w →
    ∃ g : A → B → ℝ, Nonempty (CutRank.Split g J) ∧
      ∀ x y, K (w x y) - α ≤ g x y ∧ g x y ≤ K (w x y) + β

abbrev Core (k : ℕ) (J : Type) := Fin k → Camera → J → J → ℝ
abbrev Path (k : ℕ) (J : Type) := Fin (k+1) → J

def energy (e : Fin k ≃ I) (c : Core k J) (x : Pose I) (p : Path k J) :=
  ∑ i : Fin k, c i (x (e i)) (p i.castSucc) (p i.succ)

def Model (K : Pose I → ℝ) (S : Boxes I) (e : Fin k ≃ I) (J : Type) (α β : ℝ) : Prop :=
  ∃ c : Core k J, ∀ x ∈ box S, (∀ p, K x - α ≤ energy e c x p) ∧
    ∃ p, energy e c x p ≤ K x + β

def initial (e : Fin k ≃ I) (n : ℕ) : Finset I :=
  (Finset.univ.filter (fun i : Fin k => i.val < n)).map e.toEmbedding

theorem mem_initial (e : Fin k ≃ I) (n : ℕ) (i : Fin k) :
    e i ∈ initial e n ↔ i.val < n := by simp [initial]

theorem card_initial (e : Fin k ≃ I) (n : ℕ) (hn : n ≤ k) : (initial e n).card = n := by
  rw [initial,Finset.card_map]
  symm
  conv_lhs => rw [← Fintype.card_fin n]
  exact Fintype.card_congr (show Fin n ≃ {i : Fin k // i ∈ Finset.univ.filter
      (fun j : Fin k => j.val < n)} from
    { toFun := fun i => ⟨Fin.castLE hn i,by simp [i.isLt]⟩
      invFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }) |>.trans (Fintype.card_coe _)

end OSG.Train
