import Integrated.Freeze
import Mathlib.Tactic.FieldSimp

/-! Base-chart identity. Paths may have any finite length, with forward and
backward travel. The direct pinhole objective is defined without using any jet. -/
namespace OSGProof
noncomputable section
open Matrix
namespace Optics
variable {C P : Type} [Fintype C] [Fintype P]
@[simp] theorem read_lift (v : Tri ℝ) (z : State C P) : readV (liftR v) z = v := rfl
@[simp] theorem wedge_zero (v : Tri ℝ) : wedge 0 v = 0 := by
  funext l
  fin_cases l <;> simp [wedge]
@[simp] theorem cay_zero (v : Tri ℝ) : cay 0 v = v := by simp [cay]
end Optics

namespace Scene
open Optics
variable {I K O : Type}
variable (G : Scene I K O)
def atCam (k : K) (i : Pose I) := G.rot i *ᵥ (G.point k-G.center i)
def last (i : Pose I) : List (Pose I × Bool) → Pose I
  | [] => i
  | e::xs => last e.1 xs
def target (o : O) := last (G.anchor (G.track o)) (G.path o)
def cameraPoint (o : O) := G.atCam (G.track o) (G.target o)
def raw (ob : O × Fin 3) : ℝ :=
  let q := G.cameraPoint ob.1
  (if ob.2 = 2 then q 0 - G.baseline else q ob.2) / q 2 - G.obs ob.1 ob.2
def front : Prop := (∀ k, 0 < G.initial k 2) ∧ (∀ o, 0 < G.cameraPoint o 2)
def orth : Prop := ∀ i, (G.rot i)ᵀ * G.rot i = 1

theorem forward (h : G.orth) (i j : Pose I) (k : K) (r : ℝ) :
    (G.rot j * (G.rot i)ᵀ) *ᵥ
    (r • G.atCam k i - r • (G.rot i *ᵥ (G.center j-G.center i))) = r • G.atCam k j := by
  unfold atCam
  rw [← smul_sub, ← mulVec_sub, sub_sub_sub_cancel_right, mulVec_smul, mulVec_mulVec,
    Matrix.mul_assoc,h i,Matrix.mul_one]

theorem backward (h : G.orth) (i j : Pose I) (k : K) (r : ℝ) :
    (G.rot i * (G.rot j)ᵀ)ᵀ *ᵥ (r • G.atCam k i) +
    r • (G.rot j *ᵥ (G.center i-G.center j)) = r • G.atCam k j := by
  unfold atCam
  rw [transpose_mul,transpose_transpose,mulVec_smul,mulVec_mulVec,Matrix.mul_assoc,h i,
    Matrix.mul_one, ← smul_add, ← mulVec_add,sub_add_sub_cancel]

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
omit [DecidableEq K] in
@[simp] theorem cam0 (i : Pose I) (b : Bool) :
    readV (cam (K:=K) i b) 0 = 0 := by cases i <;> rfl
omit [DecidableEq I] in
@[simp] theorem dp0 (k : K) : readV (dp (I:=I) k) 0 = 0 := rfl

theorem ray0 (h : G.front) (k : K) :
    readV (G.ray k).1 0 = (G.initial k 2)⁻¹ • G.atCam k (G.anchor k) ∧
    (G.ray k).2.val 0 = (G.initial k 2)⁻¹ := by
  let q := G.initial k
  let v := cross (cam (K:=K) (G.anchor k) true) (liftR q) +
    act (G.rot (G.anchor k)) (dp k - cam (G.anchor k) false)
  have hz : readV v 0 = 0 := by
    simp only [v,add_vec,cross_val,act_val,sub_vec,cam0,dp0,sub_zero,wedge_zero,
      mulVec_zero,zero_add]
  have hv (l : Fin 3) : (v l).val 0 = 0 := congrFun hz l
  have hn := (h.1 k).ne'
  constructor
  · funext l
    fin_cases l
    · change q 0 * (q 2)⁻¹ + (q 2)⁻¹ * ((v 0).val 0-q 0*(q 2)⁻¹*(v 2).val 0) = (q 2)⁻¹*q 0
      rw [hv,hv];ring
    · change q 1 * (q 2)⁻¹ + (q 2)⁻¹ * ((v 1).val 0-q 1*(q 2)⁻¹*(v 2).val 0) = (q 2)⁻¹*q 1
      rw [hv,hv];ring
    · exact (inv_mul_cancel₀ hn).symm
  · change (q 2)⁻¹ - (q 2)⁻¹*(q 2)⁻¹*(v 2).val 0 = (q 2)⁻¹
    rw [hv,mul_zero,sub_zero]

omit [DecidableEq K] in
theorem move0 (h : G.orth) (k : K) (i : Pose I) (e : Pose I × Bool) (v : Tri (T I K))
    (r : T I K) (hv : readV v 0 = r.val 0 • G.atCam k i) :
    readV (G.travel none (i,v) e r).2 0 = r.val 0 • G.atCam k e.1 := by
  rcases e with ⟨j,b⟩
  cases b <;> simp only [travel, Bool.false_eq_true, if_false,if_true,edge,hold,act_val,
    add_vec,sub_vec,turn_val,neg_vec,scale_val,read_lift,cam0,cross_val,hv,
    wedge_zero, mulVec_zero, sub_zero, add_zero,neg_zero,cay_zero]
  · exact G.forward h i j k _
  · exact G.backward h i j k _

omit [DecidableEq K] in
theorem walk0 (h : G.orth) (k : K) (xs : List (Pose I × Bool)) (i : Pose I)
    (v : Tri (T I K)) (r : T I K) (hv : readV v 0 = r.val 0 • G.atCam k i) :
    readV (xs.foldl (fun s e => G.travel none s e r) (i,v)).2 0 =
    r.val 0 • G.atCam k (last i xs) := by
  induction xs generalizing i v with
  | nil => exact hv
  | cons e xs ih =>
    rw [List.foldl_cons,last]
    exact ih e.1 _ (G.move0 h k i e v r hv)

theorem observed0 (h : G.orth) (hf : G.front) (o : O) :
    readV (G.observe none o).1 0 =
      (G.observe none o).2.val 0 • G.cameraPoint o ∧ 0 < (G.observe none o).2.val 0 := by
  have hr := G.ray0 hf (G.track o)
  constructor
  · apply G.walk0 h (G.track o) (G.path o) _ _ (G.ray (G.track o)).2
    rw [hr.2]
    exact hr.1
  · change 0 < (G.ray (G.track o)).2.val 0
    rw [hr.2]
    exact inv_pos.mpr (hf.1 _)

theorem initialVisible (h : G.orth) (hf : G.front) : (G.model none).visible 0 := by
  intro ob
  have hr := G.observed0 h hf ob.1
  refine ⟨?_,hr.2⟩
  change 0 < readV (G.observe none ob.1).1 0 2
  rw [hr.1]
  exact mul_pos hr.2 (hf.2 ob.1)

theorem physical (h : G.orth) (hf : G.front) :
    (G.model none).residual 0 = G.raw := by
  funext ob
  obtain ⟨hu,hr⟩ := G.observed0 h hf ob.1
  have eq (l : Fin 3) : ((G.observe none ob.1).1 l).val 0 =
      (G.observe none ob.1).2.val 0 * G.cameraPoint ob.1 l := congrFun hu l
  simp only [Model.residual,Row.residual,model,raw]
  split
  · rw [sub_val,mul_val,lit_val,eq,eq, mul_comm G.baseline, ← mul_sub,
        mul_div_mul_left _ _ hr.ne']
  · rw [eq,eq,mul_div_mul_left _ _ hr.ne']
end Scene
end
end OSGProof
