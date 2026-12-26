import OSGFull.TrainLower
import OSGFull.TrainCore
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


def Growth (P : Type → ℝ → Prop) (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m : ℕ,
    0 < m ∧ (m:ℝ) ≤ C * (Real.sqrt ε)⁻¹ ^ r ∧ P (Fin m) ε

theorem Cut.change {K : Pose I → ℝ} {S : Boxes I} {s : Finset I} {α β : ℝ}
    (h : Cut K S s J α β) {J' : Type} (e : J ≃ J') : Cut K S s J' α β := by
  intro A B w hw
  obtain ⟨g,⟨d⟩,hg⟩ := h A B w hw
  exact ⟨g,reindex d e,hg⟩

theorem Model.change {K : Pose I → ℝ} {S : Boxes I} {e : Fin k ≃ I} {α β : ℝ}
    (h : Model K S e J α β) {J' : Type} (a : J ≃ J') : Model K S e J' α β := by
  obtain ⟨c,hc⟩ := h
  let c' : Core k J' := fun i x l r => c i x (a.symm l) (a.symm r)
  refine ⟨c',?_⟩
  intro x hx
  obtain ⟨hlo,p,hp⟩ := hc x hx
  refine ⟨fun q => hlo (a.symm ∘ q),a ∘ p,?_⟩
  simpa only [energy,c',Function.comp_apply,Equiv.symm_apply_apply] using hp

def Shared (K : Pose I → ℝ) (S : Boxes I) [Fintype I] (f : I → J → Camera → ℝ)
    (ε : ℝ) : Prop :=
  (∀ i j, ContinuousOn (f i j) (S i)) ∧
  ∀ x ∈ box S, (∀ j, K x ≤ ∑ i, f i j (x i)) ∧ ∃ j, (∑ i, f i j (x i)) ≤ K x + ε

variable [Fintype I] [Fintype J] {K : Pose I → ℝ} {S : Boxes I}
    {f : I → J → Camera → ℝ} {ε : ℝ}

theorem Shared.cut [Nonempty J] (h : Shared K S f ε) (s : Finset I) :
    Cut K S s J 0 ε := by
  classical
  let l := fun j (x : Pose I) => ∑ i ∈ s, f i j (x i)
  let r := fun j (x : Pose I) => ∑ i ∈ sᶜ, f i j (x i)
  have he (j : J) (x : Pose I) : l j x + r j x = ∑ i, f i j (x i) :=
    Finset.sum_add_sum_compl s _
  apply to_cut (f := l) (g := r)
  refine ⟨?_,?_,?_⟩
  · intro j x y heq
    exact Finset.sum_congr rfl fun i hi => congrArg _ (heq i hi)
  · intro j x y heq
    exact Finset.sum_congr rfl fun i hi => congrArg _ (heq i (Finset.mem_compl.mp hi))
  intro x hx
  simp only [he,sub_zero]
  exact h.2 x hx

theorem Shared.model (h : Shared K S f ε) (hs : Windows S) (e : Fin k ≃ I) (hk : 0 < k) :
    Model K S e J 0 ε := by
  let m : Fin k := ⟨0,hk⟩
  let g := fun (_ r : J) => f (e m) r
  have he (x : Pose I) (l r : J) : score m e f g x l r = ∑ i, f i r (x i) := by
    rw [← Equiv.sum_comp e (fun i => f i r (x i)),score,
      ← Finset.add_sum_erase Finset.univ (fun i => f (e i) r (x (e i))) (Finset.mem_univ m)]
    simp [g,m]
  apply realize S hs K m e f g h.1 ε
  intro x hx
  obtain ⟨hlo,j,hj⟩ := h.2 x hx
  simp only [he]
  exact ⟨fun _ => hlo,j,j,hj⟩

end OSG.Train
