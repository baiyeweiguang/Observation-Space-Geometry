import Integrated.Stereo
import Mathlib.Tactic.FinCases
namespace OSGProof
noncomputable section
open Matrix
namespace Optics
variable {C P : Type} [Fintype C] [Fintype P]

@[simp] theorem lit_val (v : ℝ) (z : State C P) : (Term.lit v).val z = v := rfl
@[simp] theorem add_val (a b : Term C P) (z) : (a+b).val z = a.val z+b.val z := rfl
@[simp] theorem sub_val (a b : Term C P) (z) : (a-b).val z = a.val z-b.val z := by
  change a.val z + -(b.val z) = _
  rw [sub_eq_add_neg]
@[simp] theorem neg_val (a : Term C P) (z) : (-a).val z = -a.val z := rfl
@[simp] theorem mul_val (a b : Term C P) (z) : (a*b).val z = a.val z*b.val z := rfl
@[simp] theorem inv_val (a : Term C P) (h) (z) : (a.reciprocal h).val z = (a.val z)⁻¹ := rfl

def readV (v : V (C:=C) (P:=P)) (z : State C P) : Tri ℝ := fun i => (v i).val z
@[simp] theorem act_val (a : Matrix (Fin 3) (Fin 3) ℝ) (v : V (C:=C) (P:=P)) (z) :
    readV (act a v) z = a *ᵥ readV v z := by
  funext i
  simp [act,readV,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]
@[simp] theorem scale_val (u : Term C P) (v : V (C:=C) (P:=P)) (z) :
    readV (scale u v) z = u.val z • readV v z := rfl
@[simp] theorem add_vec (u v : V (C:=C) (P:=P)) (z) :
    readV (u+v) z = readV u z + readV v z := rfl
@[simp] theorem sub_vec (u v : V (C:=C) (P:=P)) (z) :
    readV (u-v) z = readV u z - readV v z := by
  funext i
  exact sub_val _ _ _
@[simp] theorem neg_vec (u : V (C:=C) (P:=P)) (z) :
    readV (fun i => -(u i)) z = -readV u z := rfl
def wedge (a b : Tri ℝ) : Tri ℝ :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def cay (a v : Tri ℝ) : Tri ℝ :=
  let u := wedge a v
  v + (1+1/4*(a 0*a 0+a 1*a 1+a 2*a 2))⁻¹ • (u+(1/2:ℝ) • wedge a u)
@[simp] theorem cross_val (a v : V (C:=C) (P:=P)) (z) :
    readV (cross a v) z = wedge (readV a z) (readV v z) := by
  funext i
  fin_cases i <;> simp [cross,readV,wedge]
@[simp] theorem turn_val (a v : V (C:=C) (P:=P)) (z) :
    readV (turn a v) z = cay (readV a z) (readV v z) := by
  simp only [turn,add_vec,scale_val,cross_val,inv_val,lit_val]
  rfl
end Optics

namespace Scene
open Optics
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
variable (G : Scene I K O)

omit [DecidableEq I] [DecidableEq K] in
theorem freeze_val (a : Tri (T I K)) (z : Z I K) :
    readV (fun i => hold (some z) (a i)) 0 = readV a z := rfl

omit [DecidableEq K] in
theorem travel_freeze (z : Z I K) (i : Pose I) (dest : Pose I × Bool)
    (u v : Tri (T I K)) (a : T I K) (h : readV u 0 = readV v z) :
    let l := G.travel (some z) (i,u) dest (hold (some z) a)
    let r := G.travel none (i,v) dest a
    l.1 = r.1 ∧ readV l.2 0 = readV r.2 z := by
  rcases dest with ⟨j,b⟩
  cases b <;> simp only [travel, Bool.false_eq_true,if_false,if_true,add_vec,act_val,
    turn_val,neg_vec,scale_val,sub_vec,freeze_val,h] <;> exact ⟨trivial,rfl⟩

omit [DecidableEq K] in
theorem walk_freeze (z : Z I K) (xs : List (Pose I × Bool)) (i : Pose I)
    (u v : Tri (T I K)) (a : T I K) (h : readV u 0 = readV v z) :
    readV (xs.foldl (fun s e => G.travel (some z) s e (hold (some z) a)) (i,u)).2 0 =
    readV (xs.foldl (fun s e => G.travel none s e a) (i,v)).2 z := by
  induction xs generalizing i u v with
  | nil => exact h
  | cons dest xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    exact ih dest.1 _ _ (G.travel_freeze z i dest u v a h).2

theorem observe_freeze (z : Z I K) (o : O) :
    readV (G.observe (some z) o).1 0 = readV (G.observe none o).1 z := by
  apply G.walk_freeze z (G.path o) (G.anchor (G.track o)) _ _ (G.ray (G.track o)).2
  funext l
  change _ + (0:ℝ) = _
  exact add_zero _

theorem row_freeze (z : Z I K) (i : O × Fin 3) :
    let f := G.model (some z) i
    let a := G.model none i
    f.num.val 0 = a.num.val z ∧ f.den.val 0 = a.den.val z ∧ f.rho.val 0 = a.rho.val z := by
  have hs := G.observe_freeze z i.1
  have h (l : Fin 3) := congrFun hs l
  unfold readV at h
  simp only [model]
  refine ⟨?_, h 2,rfl⟩
  split
  · rw [sub_val,sub_val,mul_val,mul_val,h 0]
    rfl
  · exact h _

theorem visible_freeze {z : Z I K} (h : (G.model none).visible z) :
    (G.model (some z)).visible 0 := by
  intro i
  obtain ⟨_,hd,hr⟩ := G.row_freeze z i
  unfold Row.ok
  rw [hd,hr]
  exact h i

theorem residual_freeze (z : Z I K) :
    (G.model (some z)).residual 0 = (G.model none).residual z := by
  funext i
  obtain ⟨hp,hd,_⟩ := G.row_freeze z i
  unfold Model.residual Row.residual
  rw [hp,hd]
  rfl
end Scene
end
end OSGProof
