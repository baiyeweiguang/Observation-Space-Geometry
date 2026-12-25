import Integrated.EndToEnd
import Mathlib.Tactic.Module

namespace OSGProof
noncomputable section
open Matrix
namespace Optics
theorem wedge_scale (a b : Tri ℝ) (r : ℝ) : wedge a (r • b) = r • wedge a b := by
  funext i
  fin_cases i <;> simp [wedge] <;> ring
theorem cay_scale (a b : Tri ℝ) (r : ℝ) : cay a (r • b) = r • cay a b := by
  simp only [cay,wedge_scale]
  module
end Optics

namespace Scene
open Optics
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
variable (G U : Scene I K O)

def leg (z : Z I K) (i : Pose I) (e : Pose I × Bool) (y : Tri ℝ) :=
  let (a,w,b) := if e.2 then G.edge e.1 i else G.edge i e.1
  if e.2 then aᵀ *ᵥ cay (-readV w z) y + readV b z
  else cay (readV w z) (a *ᵥ (y - readV b z))

/-- A concrete decoder can be checked using frame transforms only, without a loss
or a Jacobian test. On a chain only adjacent pose pairs are checked. -/
def linked (z : Z I K) (i : Pose I) : List (Pose I × Bool) → Prop
  | [] => True
  | e::xs =>
    (∀ X : Tri ℝ, U.rot e.1 *ᵥ (X-U.center e.1) =
        G.leg z i e (U.rot i *ᵥ (X-U.center i))) ∧ linked z e.1 xs

structure Decodes (z p : Z I K) : Prop where
  calibration : U.baseline = G.baseline
  data : U.obs = G.obs
  ids : U.track = G.track
  destinations : U.target = G.target
  frames : ∀ o, G.linked U z (G.anchor (G.track o)) (G.path o)
  anchors : ∀ k, (G.ray k).2.val z • U.atCam k (G.anchor k) =
    readV (G.ray k).1 z + readV (dp k) p

omit [DecidableEq I] [DecidableEq K] in
theorem frozen_val (v : Tri (T I K)) (z p : Z I K) :
    readV (fun l => hold (some z) (v l)) p = readV v z := rfl

omit [DecidableEq K] in
theorem leg_scale (z p : Z I K) (i : Pose I) (e : Pose I × Bool)
    (q : Tri (T I K)) (r : T I K) (y : Tri ℝ) (hq : readV q p = r.val p • y) :
    readV (G.travel (some z) (i,q) e r).2 p = r.val p • G.leg z i e y := by
  rcases e with ⟨j,b⟩
  cases b <;> simp only [travel,leg,Bool.false_eq_true,if_false,if_true,
    add_vec,act_val,turn_val,neg_vec,scale_val,sub_vec,frozen_val,hq]
  · rw [← smul_sub,mulVec_smul,cay_scale]
  · rw [cay_scale,mulVec_smul,smul_add]

omit [DecidableEq K] in
theorem path_scale (z p : Z I K) (i : Pose I) (xs : List (Pose I × Bool))
    (k : K) (q : Tri (T I K)) (r : T I K)
    (hl : G.linked U z i xs) (hq : readV q p = r.val p • U.atCam k i) :
    readV (xs.foldl (fun s e => G.travel (some z) s e r) (i,q)).2 p =
      r.val p • U.atCam k (last i xs) := by
  induction xs generalizing i q with
  | nil => exact hq
  | cons e xs ih =>
    rw [linked] at hl
    rw [List.foldl_cons,last]
    apply ih e.1 (G.travel (some z) (i,q) e r).2 hl.2
    rw [G.leg_scale z p i e q r _ hq]
    exact congrArg (fun v => r.val p • v) (hl.1 (U.point k)).symm

theorem observed_scale {z p : Z I K} (H : G.Decodes U z p) (o : O) :
    readV (G.observe (some z) o).1 p =
    (G.observe (some z) o).2.val p • U.cameraPoint o := by
  unfold cameraPoint
  rw [H.ids,H.destinations]
  apply G.path_scale U z p (G.anchor (G.track o)) (G.path o) (G.track o)
    (fun l => Term.lit (((G.ray (G.track o)).1 l).val z) + dp (G.track o) l)
    (hold (some z) (G.ray (G.track o)).2) (H.frames o)
  exact (H.anchors (G.track o)).symm

theorem decoded_visible {z p : Z I K} (H : G.Decodes U z p)
    (hv : (G.model (some z)).visible p) (o : O) : 0 < U.cameraPoint o 2 := by
  have hh := hv (o,0)
  have hp : 0 < readV (G.observe (some z) o).1 p 2 := hh.1
  rw [G.observed_scale U H o,Pi.smul_apply,smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (le_of_lt hh.2)

theorem decoded {z p : Z I K} (H : G.Decodes U z p)
    (hv : (G.model (some z)).visible p) : (G.model (some z)).residual p = U.raw := by
  funext ob
  have hr : 0 < (G.observe (some z) ob.1).2.val p := (hv ob).2
  have eq (l : Fin 3) : ((G.observe (some z) ob.1).1 l).val p =
      (G.observe (some z) ob.1).2.val p * U.cameraPoint ob.1 l :=
    congrFun (G.observed_scale U H ob.1) l
  simp only [Model.residual,Row.residual,model,raw,H.calibration,H.data]
  split
  · rw [sub_val,mul_val,lit_val,eq,eq,mul_comm G.baseline,← mul_sub,
      mul_div_mul_left _ _ hr.ne']
  · rw [eq,eq,mul_div_mul_left _ _ hr.ne']

variable [Fintype O]
def recorded (n k : ℕ) (e : Bool) :=
  G.Decodes U (G.globalStep n k) (G.finish (G.globalStep n k) e)

theorem decoded_step (h : G.orth) (hf : G.front) (n k : ℕ) (e : Bool)
    (H : G.recorded U n k e) :
    (∀ o, 0 < U.cameraPoint o 2) ∧ U.inputCost = G.value n k e ∧ U.inputCost ≤ G.inputCost := by
  obtain ⟨_,hv,hs,ht⟩ := G.guarded_step (G.initialVisible h hf) n k e
  have he : U.inputCost = G.value n k e := by
    exact congrArg energy (G.decoded U H hv).symm
  exact ⟨G.decoded_visible U H hv,he,he.le.trans (hs.trans (ht.trans_eq (G.cost_at_base h hf)))⟩

theorem decoded_run (X : ℕ → Scene I K O) (n k : ℕ → ℕ) (e : ℕ → Bool)
    (ho : ∀ i, (X i).orth) (hf : ∀ i, (X i).front)
    (hd : ∀ i, (X i).recorded (X (i+1)) (n i) (k i) (e i)) :
    Antitone (fun i => (X i).inputCost) := by
  apply antitone_nat_of_succ_le
  intro i
  exact ((X i).decoded_step _ (ho i) (hf i) _ _ _ (hd i)).2.2

end Scene
end
end OSGProof
