import OSGFull.RefRankScale
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {I J P Q : Type}

def offset : V3 := ![0,0,1]

def group (C : I → V3) (D : J → V3) (r : ℝ) : I ⊕ J → V3 :=
  Sum.elim (fun i => r • C i) (fun j => r • D j + offset)

variable (C : I → V3) (D : J → V3) (X : P → V3) (Y : Q → V3)

def moved (a : P ⊕ Q) (i : I ⊕ J) (r : ℝ) := group X Y r a - group C D r i

def scaled (r : ℝ) (x : V3) (k : Axis) (l : DOF) :=
  r * (feature 1 x k l * colScale r l)

def entry (r : ℝ) (k : Axis) (l : DOF) : P ⊕ Q → I ⊕ J → ℝ
  | .inl a,.inl i => feature 1 (X a - C i) k l
  | .inr a,.inr i => feature 1 (Y a - D i) k l
  | .inl a,.inr i => scaled r (moved C D X Y (.inl a) (.inr i) r) k l
  | .inr a,.inl i => scaled r (moved C D X Y (.inr a) (.inl i) r) k l

def joined (r : ℝ) : Matrix ((P ⊕ Q) × Axis) ((I ⊕ J) × DOF) ℝ :=
  Matrix.of fun a i => entry C D X Y r a.2 i.2 a.1 i.1

theorem moved_smooth (a : P ⊕ Q) (i : I ⊕ J) :
    ContDiff ℝ ω (moved C D X Y a i) := by
  unfold moved; cases a <;> cases i <;> simp only [group,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem joined_smooth (a : (P ⊕ Q) × Axis) (i : (I ⊕ J) × DOF) :
    ContDiffAt ℝ ω (fun r => joined C D X Y r a i) 0 := by
  rcases a with ⟨a|a,k⟩ <;> rcases i with ⟨i|i,l⟩ <;> simp only [joined,Matrix.of_apply,entry]
  · exact contDiffAt_const
  · exact analytic_scaled (moved_smooth C D X Y (.inl a) (.inr i)).contDiffAt
      (by simp [moved,group,offset]) k l
  · exact analytic_scaled (moved_smooth C D X Y (.inr a) (.inl i)).contDiffAt
      (by simp [moved,group,offset]) k l
  · exact contDiffAt_const

theorem entry_formula {r : ℝ} (hr : r ≠ 0) (k : Axis) (l : DOF)
    (a : P ⊕ Q) (i : I ⊕ J) :
    entry C D X Y r k l a i = scaled r (moved C D X Y a i r) k l := by
  cases a <;> cases i
  · simp only [entry,scaled,moved,group,Sum.elim_inl,← smul_sub,scale_feature _ hr]
  · rfl
  · rfl
  · simp only [entry,scaled,moved,group,Sum.elim_inr,add_sub_add_right_eq_sub,
      ← smul_sub,scale_feature _ hr]

variable [Fintype I] [Fintype J]

theorem joined_zero (h : Full C X) (g : Full D Y) :
    Function.Injective (joined C D X Y 0).mulVec := by
  have hl (v : (I ⊕ J) × DOF → ℝ) (a : P × Axis) :
      (joined C D X Y 0 *ᵥ v) (.inl a.1,a.2) =
      (parallel C X *ᵥ fun i => v (.inl i.1,i.2)) a := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,joined,entry,
      scaled,parallel,block]
  have hr (v : (I ⊕ J) × DOF → ℝ) (a : Q × Axis) :
      (joined C D X Y 0 *ᵥ v) (.inr a.1,a.2) =
      (parallel D Y *ᵥ fun i => v (.inr i.1,i.2)) a := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,joined,entry,
      scaled,parallel,block]
  intro v w he
  have hv := h.inj (funext fun a => (hl v a).symm.trans ((congrFun he _).trans (hl w a)))
  have hw := g.inj (funext fun a => (hr v a).symm.trans ((congrFun he _).trans (hr w a)))
  funext i
  rcases i with ⟨i|i,k⟩
  · exact congrFun hv (i,k)
  · exact congrFun hw (i,k)

end OSG.RefRank
