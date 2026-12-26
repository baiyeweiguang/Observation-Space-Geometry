import OSGPath.Flow
noncomputable section
open Matrix
namespace OSG.Axes
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The linear part of an arbitrary Euclidean distance-preserving map.
The origin's preimage is obtained from the matrix, without surjectivity. -/
theorem recover (f : (n → ℝ) → n → ℝ)
    (he : ∀ x y, (f x - f y) ⬝ᵥ (f x - f y) = (x-y) ⬝ᵥ (x-y)) :
    let Q : Matrix n n ℝ := Matrix.of fun i j => (f (Pi.single j 1) - f 0) i
    Qᵀ * Q = 1 ∧ ∃ c, f c = 0 ∧ (∀ x, f x = Q *ᵥ (x-c)) ∧
      ∀ z, f z = 0 → z = c := by
  let d := fun x => f x - f 0
  let Q : Matrix n n ℝ := Matrix.of fun i j => d (Pi.single j 1) i
  have pair (x y : n → ℝ) : d x ⬝ᵥ d y = x ⬝ᵥ y := by
    have hx : d x ⬝ᵥ d x = x ⬝ᵥ x := by simpa only [d,sub_zero] using he x 0
    have hy : d y ⬝ᵥ d y = y ⬝ᵥ y := by simpa only [d,sub_zero] using he y 0
    have hp : (d x-d y) ⬝ᵥ (d x-d y) = (x-y) ⬝ᵥ (x-y) := by
      unfold d
      rw [sub_sub_sub_cancel_right,he]
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm (d y) (d x),dotProduct_comm y x] at hp
    linarith
  have ht (x : n → ℝ) : Qᵀ *ᵥ d x = x := by
    funext i
    change d (Pi.single i 1) ⬝ᵥ d x = x i
    rw [pair]
    simp [dotProduct,Pi.single_apply]
  have hq : Qᵀ * Q = 1 := by
    ext i j
    change d (Pi.single i 1) ⬝ᵥ d (Pi.single j 1) = _
    rw [pair]
    simp [dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm]
  have hh := Matrix.mul_eq_one_comm.mp hq
  have ha (x : n → ℝ) : Q *ᵥ x = f x - f 0 := by
    simpa only [mulVec_mulVec,hh,one_mulVec] using
      (congrArg Q.mulVec (ht x)).symm
  let c := -(Qᵀ *ᵥ f 0)
  have hc : Q *ᵥ c = -f 0 := by unfold c;rw [mulVec_neg,mulVec_mulVec,hh,one_mulVec]
  refine ⟨hq,c,?_,fun x => ?_,fun z hz => ?_⟩
  · rw [ha] at hc
    exact sub_eq_iff_eq_add.mp hc |>.trans (neg_add_cancel _)
  · change f x = Q *ᵥ (x-c)
    rw [mulVec_sub,hc,ha]
    abel
  · have ez := ht z
    unfold d at ez
    rw [hz,zero_sub,mulVec_neg] at ez
    exact ez.symm
end OSG.Axes
