import OSGFull.Dual
import ObsGeom.RayOblique
noncomputable section
open Matrix OSG.Flow ObsGeom
namespace OSG.Tracks
abbrev Coord (n : ℕ) := Fin n × Fin 3
abbrev V (n : ℕ) := Coord n → ℝ
def diff (n : ℕ) : Matrix (Coord n) (Coord (n+1)) ℝ :=
  Matrix.of fun p =>
    Pi.single (p.1.succ,p.2) 1 - Pi.single (p.1.castSucc,p.2) 1
def accum (n : ℕ) : Matrix (Coord (n+1)) (Coord n) ℝ :=
  Matrix.of fun p q => if q.1.val < p.1.val ∧ q.2 = p.2 then 1 else 0

variable {n : ℕ}
theorem diff_apply (x : V (n+1)) (i : Fin n) (j : Fin 3) :
    (diff n *ᵥ x) (i,j) = x (i.succ,j) - x (i.castSucc,j) := by
  simp [diff,mulVec,sub_mul,Finset.sum_sub_distrib,dotProduct,Pi.single_apply]

theorem right_inverse (n : ℕ) : diff n * accum n = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (diff n *ᵥ fun s => accum n s (k,l)) (i,j) = _
  rw [diff_apply]
  simp only [accum,Matrix.of_apply,Fin.val_succ,Fin.val_castSucc,one_apply,Prod.mk.injEq]
  by_cases hl : l = j
  · subst l
    by_cases hk : k = i
    · subst k
      simp
    · have hn : i.val ≠ k.val := fun e => hk (Fin.ext e.symm)
      simp only [Ne.symm hk,↓reduceIte,and_true]
      split <;> split <;> first | omega | ring
  · simp [hl,Ne.symm hl]

theorem injective_dual (n : ℕ) : Function.Injective (diff n)ᵀ.mulVec := by
  intro x y h
  have e := congrArg (fun u => (accum n)ᵀ *ᵥ u) h
  simpa only [mulVec_mulVec,← transpose_mul,right_inverse,transpose_one,one_mulVec] using e

theorem fiber (x y : V (n+1)) :
    diff n *ᵥ x = diff n *ᵥ y ↔
      ∃ p : V3, ∀ i j, x (i,j) = y (i,j) + p j := by
  constructor
  · intro h
    refine ⟨fun j => x (0,j)-y (0,j),fun i j => ?_⟩
    induction i using Fin.induction with
    | zero => ring
    | succ i ih =>
      have he := congrFun h (i,j)
      rw [diff_apply,diff_apply] at he
      linarith
  · rintro ⟨p,h⟩
    ext ⟨i,j⟩
    rw [diff_apply,diff_apply,h,h]
    ring

theorem laplace (W : Matrix (Coord (n+1)) (Coord (n+1)) ℝ) (hw : W.PosDef) :
    (diff n * W⁻¹ * (diff n)ᵀ).PosDef := by
  simpa using hw.inv.conjTranspose_mul_mul_same (injective_dual n)

theorem minimum (W : Matrix (Coord (n+1)) (Coord (n+1)) ℝ) (hw : W.PosDef)
    (a : V n) :
    let K := diff n * W⁻¹ * (diff n)ᵀ
    let u := W⁻¹ *ᵥ (diff n)ᵀ *ᵥ K⁻¹ *ᵥ a
    diff n *ᵥ u = a ∧ u ⬝ᵥ W *ᵥ u = a ⬝ᵥ K⁻¹ *ᵥ a ∧
    ∀ x : V (n+1), diff n *ᵥ x = a → u ⬝ᵥ W *ᵥ u ≤ x ⬝ᵥ W *ᵥ x := by
  let K := diff n * W⁻¹ * (diff n)ᵀ
  let u := W⁻¹ *ᵥ (diff n)ᵀ *ᵥ K⁻¹ *ᵥ a
  have ht : Wᵀ = W := by simpa using hw.isHermitian.eq
  have hk : IsUnit K := (laplace W hw).isUnit
  have hd : diff n *ᵥ u = a := by
    unfold u
    rw [mulVec_mulVec _ (diff n),mulVec_mulVec _ (diff n * W⁻¹)]
    change K *ᵥ K⁻¹ *ᵥ a = a
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hk),one_mulVec]
  have hu : W *ᵥ u = (diff n)ᵀ *ᵥ K⁻¹ *ᵥ a := by
    unfold u
    rw [mulVec_mulVec _ W,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hw.isUnit),one_mulVec]
  have he (x : V (n+1)) (hx : diff n *ᵥ x = a) : x ⬝ᵥ W *ᵥ u = a ⬝ᵥ K⁻¹ *ᵥ a := by
    rw [hu,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,hx]
  refine ⟨hd,he u hd,fun x hx => ?_⟩
  have hn : 0 ≤ (x-u) ⬝ᵥ W *ᵥ (x-u) := by
    simpa using hw.posSemidef.dotProduct_mulVec_nonneg (x-u)
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,Query.symmetry W ht u x,
    he x hx,he u hd] at hn
  change u ⬝ᵥ W *ᵥ u ≤ _
  rw [he u hd]
  linarith
end OSG.Tracks
