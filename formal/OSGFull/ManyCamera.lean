import OSGFull.Strata
import OSGFull.CloudStress
open Matrix ObsGeom Module Finset
noncomputable section
namespace OSG.Many

structure View where
  U : M3
  C : V3
  z : ℝ
  y : Fin 2 → ℝ
  rot : Proper U
  pos : 0 < z

def ray (a : View) : V3 := ![a.y 0,a.y 1,1]
def axis (a : View) : V3 := fun i => a.U i 2
def point (a : View) := a.C + a.z • (a.U *ᵥ ray a)
def rhs (a : View) := a.z + axis a ⬝ᵥ a.C
def project (a : View) (x : V3) := a.Uᵀ *ᵥ (x-a.C)
def cost (a : View) (x : V3) :=
  let q := project a x
  (q 0 / q 2 - a.y 0)^2 + (q 1 / q 2 - a.y 1)^2
def weight (a : View) := 1 / a.z^2

theorem norm_axis (a : View) : axis a ⬝ᵥ axis a = 1 :=
  (congrArg (fun R : M3 => R 2 2) a.rot.1).trans (by simp)

theorem depth (a : View) (x : V3) : project a x 2 = a.z ↔ axis a ⬝ᵥ x = rhs a := by
  change (axis a ⬝ᵥ (x-a.C)) = _ ↔ _
  rw [dotProduct_sub,sub_eq_iff_eq_add,rhs]

theorem rotated (a : View) (x : V3) : project a x - a.z • ray a = a.Uᵀ *ᵥ (x-point a) := by
  rw [point,← sub_sub,mulVec_sub,mulVec_smul,mulVec_mulVec,a.rot.1,one_mulVec]
  rfl

theorem pinhole (a : View) (x : V3) (h : project a x 2 = a.z) :
    cost a x = weight a * ((x-point a) ⬝ᵥ (x-point a)) := by
  have he := proper_dot (proper_transpose a.rot) (x-point a) (x-point a)
  rw [← rotated] at he
  have hz := a.pos
  rw [← he]
  simp only [cost,weight,dotProduct,Fin.sum_univ_three,Pi.sub_apply,h,Pi.smul_apply,ray,
    smul_eq_mul]
  simp
  field_simp

variable {I : Type} [Fintype I]
def axes (a : I → View) : Matrix I (Fin 3) ℝ := Matrix.of fun i => axis (a i)
def offsets (a : I → View) := fun i => rhs (a i)
def physical (a : I → View) (x : V3) := ∀ i, project (a i) x 2 = (a i).z
def total (a : I → View) (x : V3) := ∑ i, cost (a i) x
def energy (w : I → ℝ) (p : I → V3) (x : V3) := ∑ i, w i * ((x-p i) ⬝ᵥ (x-p i))

omit [Fintype I] in
theorem realizing (a : I → View) (x : V3) : physical a x ↔ axes a *ᵥ x = offsets a := by
  simp only [physical,depth,funext_iff,axes,offsets,mulVec,of_apply]

theorem cost_eq (a : I → View) (x : V3) (h : physical a x) :
    total a x = energy (weight ∘ a) (point ∘ a) x :=
  sum_congr rfl fun i _ => pinhole _ _ (h i)

theorem positive [Nonempty I] (a : I → View) : 0 < ∑ i, weight (a i) := by
  exact sum_pos (fun i _ => one_div_pos.mpr (pow_pos (a i).pos 2)) univ_nonempty
end OSG.Many
