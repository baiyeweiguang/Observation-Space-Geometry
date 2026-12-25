import Integrated.Freeze
import Integrated.Descent
namespace OSGProof
noncomputable section
open Filter Topology Matrix
open scoped Classical
variable {C P O : Type} [Fintype C] [Fintype P] [Fintype O]
namespace Model
variable (M : Model C P O)
def accept (z w : State C P) : State C P := if M.improves z w then w else z
theorem keep {z : State C P} (hv : M.visible z) (w : State C P) :
    M.visible (M.accept z w) ∧ M.cost (M.accept z w) ≤ M.cost z := by
  unfold accept
  split
  · next h => exact ⟨h.1,h.2.le⟩
  · exact ⟨hv,le_rfl⟩
theorem accept_le (z w : State C P) (hw : M.visible w) :
    M.cost (M.accept z w) ≤ M.cost w := by
  unfold accept
  split
  · exact le_rfl
  · next h => exact le_of_not_gt (fun H => h ⟨hw,H⟩)

variable [DecidableEq C] [DecidableEq P]
def search : ℕ → State C P
  | 0 => M.accept 0 (M.trial 0)
  | n+1 =>
      let prev := search n
      if M.cost prev < M.cost 0 then prev else M.accept 0 (M.trial (n+1))

theorem search_safe (hv : M.visible 0) (n : ℕ) :
    M.visible (M.search n) ∧ M.cost (M.search n) ≤ M.cost 0 := by
  induction n with
  | zero => exact M.keep hv _
  | succ n ih =>
    rw [search]
    split
    · exact ih
    · exact M.keep hv _

theorem search_strict (n : ℕ) (h : M.improves 0 (M.trial n)) :
    M.cost (M.search n) < M.cost 0 := by
  cases n with
  | zero => exact lt_of_le_of_lt (M.accept_le _ _ h.1) h.2
  | succ n =>
    rw [search]
    split
    · assumption
    · exact lt_of_le_of_lt (M.accept_le _ _ h.1) h.2

theorem full_first (n : ℕ) (h : M.improves 0 M.predict) : M.search n = M.predict := by
  induction n with
  | zero =>
    have h0 : M.trial 0 = M.predict := by simp [trial,line]
    rw [search,h0,accept,if_pos h]
  | succ n ih => rw [search]; rw [ih,if_pos h.2]

/-- Attempt at most k pullback corrections. Rejection retains the current trial. -/
def refineSteps : ℕ → State C P → State C P
  | 0,z => z
  | k+1,z =>
    let w := z + M.correction z
    if M.improves z w then refineSteps k w else z

theorem refine_safe (k : ℕ) (z : State C P) (h : M.visible z) :
    M.visible (M.refineSteps k z) ∧ M.cost (M.refineSteps k z) ≤ M.cost z := by
  induction k generalizing z with
  | zero => exact ⟨h,le_rfl⟩
  | succ k ih =>
    rw [refineSteps]
    split
    · next hw =>
      have hb := ih _ hw.1
      exact ⟨hb.1,hb.2.trans hw.2.le⟩
    · exact ⟨h,le_rfl⟩

def stage (n k : ℕ) : State C P :=
  if M.improves 0 M.predict then M.refineSteps k M.predict else M.search n

theorem stage_safe (hv : M.visible 0) (n k : ℕ) :
    M.visible (M.stage n k) ∧ M.cost (M.stage n k) ≤ M.cost (M.search n) := by
  unfold stage
  split
  · next h =>
    rw [M.full_first n h]
    exact M.refine_safe _ _ h.1
  · exact ⟨(M.search_safe hv n).1,le_rfl⟩
end Model

namespace Scene
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
variable (G : Scene I K O)

/-- Global proposal, including accepted corrections. -/
def globalStep (n k : ℕ) := (G.model none).stage n k
/-- Cartesian point-only solve in the frozen camera chart. -/
def pointStep (z : Z I K) : Z I K :=
  let M := G.model (some z)
  (0,(M.jac 0).points (M.residual 0))

def finish (z : Z I K) (enable : Bool) : Z I K :=
  if enable then (G.model (some z)).accept 0 (G.pointStep z) else 0

def value (n k : ℕ) (enable : Bool) :=
  let z := G.globalStep n k
  (G.model (some z)).cost (G.finish z enable)

theorem cost_freeze (z : Z I K) :
    (G.model (some z)).cost 0 = (G.model none).cost z := by
  unfold Model.cost
  rw [G.residual_freeze]

theorem finish_safe (z : Z I K) (h : (G.model none).visible z) (e : Bool) :
    (G.model (some z)).visible (G.finish z e) ∧
    (G.model (some z)).cost (G.finish z e) ≤ (G.model none).cost z := by
  rw [← G.cost_freeze]
  have hv := G.visible_freeze h
  cases e
  · exact ⟨hv,le_rfl⟩
  · exact (G.model (some z)).keep hv _

theorem guarded_step (hv : (G.model none).visible 0) (n k : ℕ) (e : Bool) :
    (G.model none).visible (G.globalStep n k) ∧
    (G.model (some (G.globalStep n k))).visible (G.finish (G.globalStep n k) e) ∧
    G.value n k e ≤ (G.model none).cost ((G.model none).search n) ∧
    (G.model none).cost ((G.model none).search n) ≤ (G.model none).cost 0 := by
  have hg := (G.model none).stage_safe hv n k
  have hf := G.finish_safe (G.globalStep n k) hg.1 e
  exact ⟨hg.1,hf.1,hf.2.trans hg.2,((G.model none).search_safe hv n).2⟩

theorem downhill (hv : (G.model none).visible 0) (hr : ((G.model none).jac 0).regular)
    (hn : (G.model none).gradient 0 ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k e, G.value n k e < (G.model none).cost 0 := by
  filter_upwards [(G.model none).eventually_improves hr hv hn] with n h
  intro k e
  exact lt_of_le_of_lt (G.guarded_step hv n k e).2.2.1 ((G.model none).search_strict n h)
end Scene
end
end OSGProof
