import ObsGeom.Shape
open Matrix ObsGeom
noncomputable section
namespace OSG.Wheel

theorem edge_alignment {A B C D : M3} (ha : Aᵀ * A = 1) (hd : Dᵀ * D = 1)
    (h : D * Cᵀ = B * Aᵀ) : Cᵀ * A = Dᵀ * B := by
  have he := congrArg (fun R : M3 => Dᵀ * R * A) h
  simp only [← Matrix.mul_assoc,hd,Matrix.one_mul] at he
  rwa [Matrix.mul_assoc _ Aᵀ A,ha,Matrix.mul_one] at he

theorem cycle {n : ℕ} (A B C D : Fin (n+1) → M3) (Q : M3)
    (ha : ∀ i, Proper (A i)) (hb : ∀ i, Proper (B i))
    (hc : ∀ i, Proper (C i)) (hd : ∀ i, Proper (D i)) (hq : Proper Q)
    (h₁ : ∀ i, D i * (C i)ᵀ = B i * (if i = 0 then A i * Q else A i)ᵀ)
    (h₂ : ∀ i, D i * (C (i+1))ᵀ = B i * (A (i+1))ᵀ) : Q = 1 := by
  let F := fun i => (C i)ᵀ * A i
  have step (i : Fin (n+1)) : F (i+1) = if i = 0 then F i * Q else F i := by
    have e := congrArg Matrix.transpose
      (edge_alignment (hc (i+1)).1 (hb i).1 (h₂ i).symm)
    simp only [transpose_mul,transpose_transpose] at e
    have ht : (if i = 0 then A i * Q else A i)ᵀ *
        (if i = 0 then A i * Q else A i) = 1 := by
      split
      · rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (A i)ᵀ (A i),
          (ha i).1,Matrix.mul_one,hq.1]
      · exact (ha i).1
    unfold F
    rw [e,← edge_alignment ht (hd i).1 (h₁ i)]
    split
    · exact (Matrix.mul_assoc _ _ _).symm
    · rfl
  have propagate (i : Fin (n+1)) : F (i+1) = F 0 * Q := by
    induction i using Fin.induction with
    | zero => rw [step,if_pos rfl]
    | succ i ih =>
      rw [step,if_neg i.succ_ne_zero]
      rwa [Fin.coeSucc_eq_succ] at ih
  have closed := propagate (Fin.last n)
  rw [Fin.last_add_one] at closed
  have inv : (A 0)ᵀ * C 0 * F 0 = 1 := by
    unfold F
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (C 0) (C 0)ᵀ,
      Matrix.mul_eq_one_comm.mp (hc 0).1,Matrix.mul_one,(ha 0).1]
  have he := congrArg (fun R : M3 => (A 0)ᵀ * C 0 * R) closed.symm
  change (A 0)ᵀ * C 0 * (F 0 * Q) = (A 0)ᵀ * C 0 * F 0 at he
  rwa [← Matrix.mul_assoc _ (F 0) Q,inv,Matrix.one_mul] at he

end OSG.Wheel
