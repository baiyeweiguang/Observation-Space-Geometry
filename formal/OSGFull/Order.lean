import OSGFull.SquareRoot
noncomputable section
open Matrix
namespace OSG.Order
variable {n : Type} [Fintype n] [DecidableEq n]
def pos (n : Type) [Fintype n] : n ≃ Fin (Fintype.card n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
abbrev Sq (n : Type) := Matrix n n ℝ
abbrev V (n : Type) := n → ℝ
def rot {A : Sq n} (h : A.IsHermitian) : Sq n := h.eigenvectorUnitary

theorem axes {A : Sq n} (h : A.IsHermitian) :
    rot h * (rot h)ᵀ = 1 ∧ (rot h)ᵀ * rot h = 1 ∧
    (rot h)ᵀ * A * rot h = diagonal h.eigenvalues := by
  have ho : rot h * (rot h)ᵀ = 1 := by
    simpa only [rot,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine ⟨ho,Matrix.mul_eq_one_comm.mp ho,?_⟩
  simpa only [rot,Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
    using h.conjStarAlgAut_star_eigenvectorUnitary

theorem diagonalize {A : Sq n} (h : A.IsHermitian) (x : V n) :
    let y := (rot h)ᵀ *ᵥ x
    (x ⬝ᵥ x = ∑ i, (y i)^2) ∧
    x ⬝ᵥ A *ᵥ x = ∑ i, h.eigenvalues i * (y i)^2 := by
  let y := (rot h)ᵀ *ᵥ x
  have hr : rot h *ᵥ y = x := by rw [show y = _ from (rfl : y = (rot h)ᵀ *ᵥ x),mulVec_mulVec,
    (axes h).1,one_mulVec]
  have he : (rot h *ᵥ y) ⬝ᵥ A *ᵥ (rot h *ᵥ y) =
      y ⬝ᵥ diagonal h.eigenvalues *ᵥ y := by
    rw [← (axes h).2.2,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec y,
      ← mulVec_transpose,transpose_transpose]
  rw [hr] at he
  constructor
  · have ht : y ⬝ᵥ y = x ⬝ᵥ x := by
      change ((rot h)ᵀ *ᵥ x) ⬝ᵥ y = _
      rw [mulVec_transpose,← dotProduct_mulVec,hr]
    rw [← ht]
    exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  · rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    change y i * (diagonal h.eigenvalues *ᵥ y) i = _ * (y i)^2
    simp [mulVec,dotProduct,diagonal_apply]
    ring

omit [DecidableEq n] in
theorem overlap (A : Sq n) (i : n) :
    ∃ u : V n, u ≠ 0 ∧ (∀ j, pos n i < pos n j → u j = 0) ∧
      ∀ j, pos n j < pos n i → (A *ᵥ u) j = 0 := by
  classical
  let H := {j // pos n j ≤ pos n i}
  let L := {j // pos n j < pos n i}
  let embed : L → H := fun j => ⟨j.1,j.2.le⟩
  have he : Function.Injective embed := fun _ _ e => Subtype.ext (congrArg (fun j : H => j.1) e)
  have hn : ¬Function.Surjective embed := by
    intro hs
    obtain ⟨j,hj⟩ := hs ⟨i,le_rfl⟩
    have e : j.1 = i := congrArg Subtype.val hj
    exact (ne_of_lt j.2) (congrArg (pos n) e)
  have hlt : Fintype.card L < Fintype.card H :=
    Fintype.card_lt_of_injective_not_surjective embed he hn
  let pad : V H →ₗ[ℝ] V n :=
    { toFun := fun x j => if h : pos n j ≤ pos n i then x ⟨j,h⟩ else 0
      map_add' := by intro x y;funext j;simp;split <;> simp
      map_smul' := by intro r x;funext j;simp }
  let pick : V n →ₗ[ℝ] V L :=
    { toFun := fun u j => u j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := pick.comp (A.mulVecLin.comp pad)
  have hk : LinearMap.ker B ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [V,Module.finrank_pi] using hlt)
  obtain ⟨v,hv,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨pad v,?_,fun j hj => ?_,fun j hj => congrFun (LinearMap.mem_ker.mp hv) ⟨j,hj⟩⟩
  · intro hz
    apply hnz
    funext j
    simpa [pad,j.2] using congrFun hz j.1
  · simp [pad,not_le.mpr hj]

theorem ordered {A B : Sq n} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hle : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) (i : n) : ha.eigenvalues i ≤ hb.eigenvalues i := by
  obtain ⟨u,hn,hu,hv⟩ := overlap ((rot hb)ᵀ * rot ha) i
  let x := rot ha *ᵥ u
  have he : (rot ha)ᵀ *ᵥ x = u := by
    unfold x
    rw [mulVec_mulVec,(axes ha).2.1,one_mulVec]
  have hx : x ≠ 0 := fun h => hn (by rw [← he,h,mulVec_zero])
  have hp : 0 < x ⬝ᵥ x := by
    simpa using (Matrix.PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hx
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (le_trans (hle x) ?_)
  · rw [(diagonalize ha x).1,(diagonalize ha x).2,he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : pos n j ≤ pos n i
    · exact mul_le_mul_of_nonneg_right (ha.eigenvalues₀_antitone h) (sq_nonneg _)
    · simp [hu j (lt_of_not_ge h)]
  · rw [(diagonalize hb x).1,(diagonalize hb x).2,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : pos n i ≤ pos n j
    · exact mul_le_mul_of_nonneg_right (hb.eigenvalues₀_antitone h) (sq_nonneg _)
    · have hz : ((rot hb)ᵀ *ᵥ x) j = 0 := by rw [show x = rot ha *ᵥ u from rfl,mulVec_mulVec];exact hv j (lt_of_not_ge h)
      simp [hz]
end OSG.Order
