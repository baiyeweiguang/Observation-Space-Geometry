import OSGFull.AxialMinimum
import ObsGeom.Shape
open Set Finset Matrix ObsGeom
noncomputable section
namespace OSG.Axial
variable {p : ℕ}

def spread (s : Fin p → ℝ) := ∑ i, (s i)^2

theorem baseline (p : ℕ) (hp : 2 ≤ p) :
    ∃ s : Fin p → ℝ, Function.Injective s ∧ (∑ i, s i) = 0 ∧ 0 < spread s := by
  let m : ℝ := (∑ i : Fin p, (i.val:ℝ))/p
  let s := fun i : Fin p => (i.val:ℝ) - m
  have hi : Function.Injective s := by
    intro i j h
    have h' : (i.val:ℝ) = j.val := sub_left_inj.mp h
    exact Fin.ext (Nat.cast_injective h')
  have hn : (p:ℝ) ≠ 0 := by positivity
  refine ⟨s,hi,?_,?_⟩
  · simp only [s,m,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hn,sub_self]
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin p := ⟨1,by omega⟩
  have he : s i ≠ s j := hi.ne (by simp [i,j])
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_cases h : s i = 0
  · exact ⟨j,mem_univ _,sq_pos_of_ne_zero (fun h' => he (h.trans h'.symm))⟩
  exact ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩

def center (s : Fin p → ℝ) (t : ℝ) (j : Option (Fin p)) : V3 :=
  j.elim ![0,0,t] fun i => ![s i,0,0]
def depth (s : Fin p → ℝ) (t : ℝ) (X : V3) (j : Option (Fin p)) :=
  (X - center s t j) 2
def image (s : Fin p → ℝ) (t : ℝ) (X : V3) (j : Option (Fin p)) : Fin 2 → ℝ :=
  let q := X - center s t j
  ![q 0 / q 2,q 1 / q 2]
def obs (s : Fin p → ℝ) (a l : ℝ) (j : Option (Fin p)) : Fin 2 → ℝ :=
  j.elim ![0,Real.sqrt l / (1-(1/8)*a)] fun i => ![-s i*a,Real.sqrt l]
def visible (s : Fin p → ℝ) (t : ℝ) (X : V3) := ∀ j, 0 < depth s t X j
def error (s : Fin p → ℝ) (a t l : ℝ) (X : V3) (j : Option (Fin p)) :=
  (image s t X j 0 - obs s a l j 0)^2 + (image s t X j 1 - obs s a l j 1)^2
def raw (s : Fin p → ℝ) (a t l : ℝ) (X : V3) := ∑ j, error s a t l X j
def winner (s : Fin p → ℝ) (a t l : ℝ) : Prop :=
  ∃ X, (∀ j, depth s t X j ∈ Set.Ioo (7/36) (4/3)) ∧
    raw s a t l X = value p (spread s) a t l ∧
    ∀ Y, visible s t Y → value p (spread s) a t l ≤ raw s a t l Y ∧
      (value p (spread s) a t l = raw s a t l Y ↔ X = Y)

def world (r u v : ℝ) : V3 := ![u/r,v/r,1/r]
def reference (a l : ℝ) := world a 0 (Real.sqrt l)

theorem depth_some (s : Fin p → ℝ) (t r u v : ℝ) (j : Fin p) :
    depth s t (world r u v) (some j) = 1/r := by simp [depth,center,world]

theorem depth_none (s : Fin p → ℝ) (t r u v : ℝ) :
    depth s t (world r u v) none = 1/r-t := rfl

end OSG.Axial
