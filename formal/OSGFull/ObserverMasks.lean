import Mathlib.LinearAlgebra.Dual.Lemmas
import OSGFull.LocalAnalytic
noncomputable section
open Set Module Relation
namespace OSG.Masks
variable {K I : Type}
abbrev Center (K : Type) := K → Fin 3 → ℝ
abbrev Row (K : Type) := Module.Dual ℝ (Center K)

def diff (a b : K) (r : Fin 3) : Row K where
  toFun x := x a r - x b r
  map_add' := by intros; simp;ring
  map_smul' := by intros; simp;ring

def rows (S : Set K) : Submodule ℝ (Row K) :=
  Submodule.span ℝ {w | ∃ a ∈ S, ∃ b ∈ S, ∃ r, w = diff a b r}

theorem diff_mem {S : Set K} {a b : K} (ha : a ∈ S) (hb : b ∈ S) (r : Fin 3) :
    diff a b r ∈ rows S := Submodule.subset_span ⟨a,ha,b,hb,r,rfl⟩

theorem rows_ne {S : Set K} (h : S.Nontrivial) : rows S ≠ ⊥ := by
  classical
  obtain ⟨a,ha,b,hb,hn⟩ := h
  intro he
  have hx := diff_mem ha hb 0
  rw [he,Submodule.mem_bot] at hx
  have hy := DFunLike.congr_fun hx (fun k _ => if k = a then 1 else 0)
  simp [diff,hn.symm] at hy

variable (S : I → Set K)
def joined (a b : K) := ∃ i, a ∈ S i ∧ b ∈ S i
abbrev Component := Quotient (EqvGen.setoid (joined S))
def label (x : K) : Component S := Quotient.mk _ x
def shift : Center (Component S) →ₗ[ℝ] Center K where
  toFun f k := f (label S k)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem shift_injective : Function.Injective (shift S) := by
  intro x y he
  funext z
  induction z using Quotient.inductionOn with
  | _ k => exact congrFun he k

def total := ⨆ i, rows (S i)

theorem constant (x : Center K) (hx : x ∈ (total S).dualCoannihilator)
    {a b : K} (h : EqvGen (joined S) a b) : x a = x b := by
  induction h with
  | rel a b hab =>
    obtain ⟨i,ha,hb⟩ := hab
    funext r
    exact sub_eq_zero.mp ((Submodule.mem_dualCoannihilator x).mp hx _
      (le_iSup (fun i => rows (S i)) i (diff_mem ha hb r)))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ij jk => exact ij.trans jk

theorem kernel : (total S).dualCoannihilator = LinearMap.range (shift S) := by
  ext x
  constructor
  · intro hx
    exact ⟨Quotient.lift x (fun _ _ h => constant S x hx h),rfl⟩
  rintro ⟨f,rfl⟩
  rw [Submodule.mem_dualCoannihilator]
  let E := Module.Dual.eval ℝ (Center K) (shift S f)
  have he : total S ≤ LinearMap.ker E := by
    apply iSup_le
    intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,r,rfl⟩
    change f (label S a) r - f (label S b) r = 0
    have h : label S a = label S b := Quotient.sound (EqvGen.rel a b ⟨i,ha,hb⟩)
    rw [h,sub_self]
  exact fun _ hw => he hw

theorem dimension [Fintype K] :
    finrank ℝ (total S) = 3*(Fintype.card K - Nat.card (Component S)) := by
  classical
  letI := Fintype.ofFinite (Component S)
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (total S)
  rw [kernel,LinearMap.finrank_range_of_inj (shift_injective S)] at h
  simp [Center, Module.finrank_pi_fintype] at h
  rw [Nat.card_eq_fintype_card,Nat.mul_sub,mul_comm 3,mul_comm 3,← h,Nat.add_sub_cancel]
end OSG.Masks
