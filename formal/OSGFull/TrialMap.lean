import OSGFull.Uniform
import OSGFull.Cayley
open Matrix ObsGeom
noncomputable section
namespace OSG.Patch
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
def C (A : X → M3) := ∀ i j, ContDiff ℝ 2 (fun x => A x i j)

theorem C.tr {A : X → M3} (h : C A) : C (fun x => (A x)ᵀ) := fun i j => h j i

theorem C.mul {A B : X → M3} (h : C A) (k : C B) : C (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))).add ((h i 2).mul (k 2 j))

theorem C.mv {A : X → M3} {q : X → V3} (h : C A) (k : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (fun x => A x *ᵥ q x) := by
  apply contDiff_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have p := contDiff_pi.mp k
  exact (((h i 0).mul (p 0)).add ((h i 1).mul (p 1))).add ((h i 2).mul (p 2))

theorem C.inverse {A : X → M3} (h : C A) (u : ∀ x, IsUnit (A x)) :
    C (fun x => (A x)⁻¹) := by
  have d : ContDiff ℝ 2 (fun x => (A x).det) := by
    simp only [Matrix.det_fin_three]
    unfold C at h
    fun_prop
  have e : ContDiff ℝ 2 (fun x => (A x).det⁻¹) :=
    d.inv fun x => isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (u x))
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply e.mul
  unfold C at h
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop

theorem rotation {w : X → V3} (h : ContDiff ℝ 2 w) :
    C (fun x => Pose.rot (w x) 1) := by
  have hl : C (fun x => Pose.left (w x) 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Pose.left,Pose.skew] <;> fun_prop
  exact (hl.inverse (fun x => Pose.left_unit _ _)).mul hl.tr

variable {T E : Type} [Fintype T] [Fintype E]
abbrev Param (T E : Type) := ℝ × (T → V3) × (E → (Fin 3 → V3) × V3 × V3)
def q (a : T) (x : Param T E) : V3 := ![x.2.1 a 0,x.2.1 a 1,1]
def r (a : T) (x : Param T E) := x.2.1 a 2
def b (e : E) (x : Param T E) := (x.2.2 e).2.1
def U (e : E) (x : Param T E) :=
  Pose.rot (x.2.2 e).2.2 1 * Matrix.of (x.2.2 e).1
def walk (a : T) : List (E × Bool) → Param T E → V3
  | [],x => q a x
  | (e,true)::p,x => U e x *ᵥ (walk a p x - r a x • b e x)
  | (e,false)::p,x => (U e x)ᵀ *ᵥ walk a p x + r a x • b e x

theorem walk_smooth (a : T) (p : List (E × Bool)) : ContDiff ℝ 2 (walk a p) := by
  induction p with
  | nil =>
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [walk,q] <;> fun_prop
  | cons u p ih =>
    obtain ⟨e,d⟩ := u
    have h : C (U (T := T) e) :=
      (rotation (w := fun x : Param T E => (x.2.2 e).2.2) (by fun_prop)).mul
        (B := fun x => Matrix.of (x.2.2 e).1) (fun i j => by simp; fun_prop)
    have k : ContDiff ℝ 2 (fun x : Param T E => r a x • b e x) := by unfold r b;fun_prop
    cases d
    · exact (h.tr.mv ih).add k
    · exact h.mv (ih.sub k)
end OSG.Patch
