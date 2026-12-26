import OSGFull.Orientation
import OSGFull.Pivots
open Matrix OSGProof Scene Filter
open scoped Classical
noncomputable section
namespace OSG.Guard
variable {I K O : Type} [Fintype I] [Fintype K] [Fintype O] [DecidableEq I] [DecidableEq K]
variable (G : Scene I K O) (T : Scene.Tree I)

def valid := oriented G ∧ G.front ∧ G.routes T ∧ G.covered

def proposal (n k : ℕ) : Z I K :=
  if ((G.model none).jac 0).regular then G.globalStep n k else 0

def pointFlag (z : Z I K) (e : Bool) :=
  if IsUnit ((G.model (some z)).jac 0).D.det then e else false

def step (n k : ℕ) (e : Bool) :=
  let z := proposal G n k
  G.assemble T z (G.finish z (pointFlag G z e))

def accepted (n k : ℕ) (e : Bool) :=
  let z := proposal G n k
  (G.model (some z)).cost (G.finish z (pointFlag G z e))

theorem safe (hv : valid G T) (n k : ℕ) (e : Bool) :
    valid (step G T n k e) T ∧ (step G T n k e).inputCost = accepted G n k e ∧
    (step G T n k e).inputCost ≤ G.inputCost := by
  obtain ⟨hr,hf,ht,hc⟩ := hv
  have ho : G.orth := fun i => (hr i).1
  have hi := G.initialVisible ho hf
  let z := proposal G n k
  let p := G.finish z (pointFlag G z e)
  let H := G.assemble T z p
  have hz : (G.model none).visible z ∧ (G.model none).cost z ≤ (G.model none).cost 0 := by
    unfold z proposal
    split
    · have h := (G.model none).stage_safe hi n k
      exact ⟨h.1,h.2.trans ((G.model none).search_safe hi n).2⟩
    · exact ⟨hi,le_rfl⟩
  have hp := G.finish_safe z hz.1 (pointFlag G z e)
  have h := G.reproject ho ht z p hp.1
  have hd (o : O) : 0 < H.cameraPoint o 2 := by
    unfold H
    rw [G.assemble_point ho]
    exact h.1 o
  have ha (j : K) : 0 < H.initial j 2 := by
    obtain ⟨o,he,hj⟩ := hc j
    have hu : 0 < H.atCam (G.track o) (G.target o) 2 := hd o
    rw [he,hj] at hu
    exact hu
  have he : H.inputCost = (G.model (some z)).cost p := by
    unfold H inputCost Model.cost
    rw [G.assemble_raw ho,h.2]
  exact ⟨⟨proper_scene G hr T z p,⟨ha,hd⟩,ht,hc⟩,he,
    he.le.trans (hp.2.trans (hz.2.trans_eq (G.cost_at_base ho hf)))⟩

theorem strict (hv : valid G T) (hg : Function.Injective ((G.model none).jac 0).push)
    (hn : ((G.model none).jac 0).pull G.raw ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ k e, (step G T n k e).inputCost < G.inputCost := by
  have h := regular _ hg
  have ho : G.orth := fun i => (hv.1 i).1
  have hb : (G.model none).gradient 0 ≠ 0 := by
    rw [Model.gradient,G.physical ho hv.2.1];exact hn
  filter_upwards [G.strict_from_input ho hv.2.1 h hb] with n ht
  intro k e
  rw [(safe G T hv n k e).2.1,accepted,proposal,if_pos h]
  exact ht k _

def iterate (n k : ℕ → ℕ) (e : ℕ → Bool) : ℕ → Scene I K O
  | 0 => G
  | j+1 => step (iterate n k e j) T (n j) (k j) (e j)

theorem iterated (hv : valid G T) (n k : ℕ → ℕ) (e : ℕ → Bool) :
    let H := iterate G T n k e
    (∀ j, valid (H j) T) ∧
    (∀ j, (H (j+1)).inputCost = accepted (H j) (n j) (k j) (e j)) ∧
    Antitone (fun j => (H j).inputCost) ∧
    ∀ j, Function.Injective (((H j).model none).jac 0).push →
      (((H j).model none).jac 0).pull (H j).raw ≠ 0 →
      ∀ᶠ m : ℕ in atTop, ∀ l b, (step (H j) T m l b).inputCost < (H j).inputCost := by
  intro H
  have hs (j) : valid (H j) T := by
    induction j with
    | zero => exact hv
    | succ j ih => exact (safe _ _ ih (n j) (k j) (e j)).1
  exact ⟨hs,fun j => (safe _ _ (hs j) _ _ _).2.1,
    antitone_nat_of_succ_le (fun j => (safe _ _ (hs j) (n j) (k j) (e j)).2.2),
    fun j => strict _ _ (hs j)⟩
end OSG.Guard
