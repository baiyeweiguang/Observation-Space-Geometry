import OSGFull.RelativePath
import OSGFull.Six
open Matrix ObsGeom Module
open scoped ContDiff
noncomputable section
namespace OSG.Shape
abbrev Idx (κ : Type) := Fin 3 ⊕ κ
abbrev Cloud (κ : Type) := Idx κ → V3
variable {κ : Type} [Fintype κ]
def o : Idx κ := .inl 0
def i : Idx κ := .inl 1
def k : Idx κ := .inl 2
def F (P : Cloud κ) := base P o i k
def gram (P : Cloud κ) : V3 :=
  ![off P o i ⬝ᵥ off P o i,off P o i ⬝ᵥ off P o k,off P o k ⬝ᵥ off P o k]
def S (P : Cloud κ) : V3 × (κ → V3) :=
  (gram P,fun j => F P *ᵥ off P o (.inr j))
def gramMatrix (v : V3) : M3 :=
  !![v 0, v 1, 0; v 1, v 2, 0; 0, 0, v 0 * v 2 - (v 1)^2]

omit [Fintype κ] in
theorem expand (P : Cloud κ) : F P * (F P)ᵀ = gramMatrix (S P).1 :=
  frame_gram _ _

theorem encode (j : Idx κ) :
    ∃ f : V3 × (κ → V3) → V3, (∀ P : Cloud κ, F P *ᵥ off P o j = f (S P)) ∧
      ∀ z, DifferentiableAt ℝ f z := by
  cases j with
  | inr j => exact ⟨fun z => z.2 j,fun _ => rfl,fun _ => by fun_prop⟩
  | inl j =>
    fin_cases j
    · exact ⟨fun _ => 0,fun P => by simp [o,off],fun _ => differentiableAt_const _⟩
    · refine ⟨fun z => ![z.1 0,z.1 1,0],fun P => ?_,fun z => ?_⟩
      · change F P *ᵥ off P o i = _
        funext l
        fin_cases l
        · rfl
        · exact dotProduct_comm _ _
        · change (_ ⨯₃ _) ⬝ᵥ off P o i = 0
          rw [dotProduct_comm,dot_self_cross]
      · apply differentiableAt_pi.mpr; intro l;fin_cases l <;> simp <;> fun_prop
    · refine ⟨fun z => ![z.1 1,z.1 2,0],fun P => ?_,fun z => ?_⟩
      · change F P *ᵥ off P o k = _
        funext l
        fin_cases l
        · rfl
        · rfl
        · change (_ ⨯₃ _) ⬝ᵥ off P o k = 0
          rw [dotProduct_comm,dot_cross_self]
      · apply differentiableAt_pi.mpr; intro l;fin_cases l <;> simp <;> fun_prop

theorem orbit (P Q : Cloud κ) (h : areaSq (off P o i) (off P o k) ≠ 0) :
    S P = S Q ↔ ∃ R : M3, Proper R ∧ ∃ t : V3, ∀ j, Q j = R *ᵥ P j + t := by
  rw [← shape_iff_rigid _ _ o i k h]
  constructor
  · intro e
    have eq := congrArg Prod.fst e
    refine ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2,fun j => ?_⟩
    obtain ⟨f,hf,_⟩ := encode j
    exact (hf P).trans ((congrArg f e).trans (hf Q).symm)
  · rintro ⟨a,b,c,d⟩
    apply Prod.ext
    · simp [S,gram,a,b,c]
    · exact funext fun j => d (.inr j)

set_option maxHeartbeats 1500000 in
theorem smooth : ContDiff ℝ ∞ (S (κ := κ)) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [gram,off,dotProduct,Fin.sum_univ_three] <;> fun_prop
  · apply contDiff_pi.mpr
    intro j
    apply contDiff_pi.mpr
    intro l
    fin_cases l <;> simp [F,base,frame,off,mulVec,dotProduct,cross_apply,Fin.sum_univ_three] <;> fun_prop

omit [Fintype κ] in
theorem dF (P v : Cloud κ) :
    ∃ D, Pose.matRate (fun t : ℝ => F (P+t • v)) D := by
  let f := fun (r s : Fin 3) (t : ℝ) => F (P+t • v) r s
  refine ⟨Matrix.of fun r s => deriv (f r s) 0,fun r s => ?_⟩
  apply DifferentiableAt.hasDerivAt
  fin_cases r <;> fin_cases s <;> simp [F,base,frame,off,cross_apply] <;> fun_prop

theorem skew_from_gram (A D : M3) (h : IsUnit A.det)
    (hg : D*Aᵀ+A*Dᵀ=0) : (-(A⁻¹*D))ᵀ = -(-(A⁻¹*D)) := by
  have eq := congrArg (fun X => A⁻¹ * X * (A⁻¹)ᵀ) hg
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.nonsing_inv_mul_cancel_left A _ h,
    Matrix.mul_zero,Matrix.zero_mul,← Matrix.mul_assoc A⁻¹ D, Matrix.mul_assoc (A⁻¹*D),
    ← transpose_mul A⁻¹ A,Matrix.nonsing_inv_mul A h,transpose_one,Matrix.mul_one] at eq
  rw [transpose_neg,transpose_mul,neg_neg,neg_eq_iff_add_eq_zero]
  exact (add_comm _ _).trans eq
end OSG.Shape
