import OSGFull.Stereo
noncomputable section
open Matrix ObsGeom
namespace OSG.Tracks
variable {n : ℕ}

def motion (P : V3) (C α δ : Fin (n+1) → V3) (i : Fin (n+1)) : V3 :=
  α i ⨯₃ (P - C i) - δ i
def translation (C α δ : Fin (n+1) → V3) (i : Fin n) : V3 :=
  α i.castSucc ⨯₃ (C i.castSucc - C i.succ) + δ i.castSucc - δ i.succ
def edgeAction (P : V3) (C α δ : Fin (n+1) → V3) (i : Fin n) : V3 :=
  (α i.succ - α i.castSucc) ⨯₃ (P - C i.succ) + translation C α δ i

theorem edge_identity (P : V3) (C α δ : Fin (n+1) → V3) :
    diff n *ᵥ stack (motion P C α δ) = stack (edgeAction P C α δ) := by
  ext ⟨i,j⟩
  rw [diff_apply]
  fin_cases j <;> simp [stack,motion,edgeAction,translation,crossProduct] <;> ring!

def lifted (P : V3) (C α δ : Fin (n+1) → V3) (b : V (n+1)) (p : V3) :=
  b + stack (motion P C α δ) + stack (n := n+1) (fun _ => p)

theorem fiber_motion (P : V3) (C α δ : Fin (n+1) → V3) (b x : V (n+1)) :
    diff n *ᵥ x = diff n *ᵥ b + stack (edgeAction P C α δ) ↔
      ∃ p : V3, x = lifted P C α δ b p := by
  rw [← edge_identity,← mulVec_add,fiber]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,funext fun i => h i.1 i.2⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p,fun _ _ => rfl⟩

theorem residual_cost (J : A n) (hj : IsUnit J) (r x : V n) :
    let e := r + J *ᵥ x
    let u := J⁻¹ *ᵥ r + x
    e ⬝ᵥ e = u ⬝ᵥ (Jᵀ * J) *ᵥ u := by
  have he : J *ᵥ (J⁻¹ *ᵥ r + x) = r + J *ᵥ x := by
    rw [mulVec_add,mulVec_mulVec,mul_nonsing_inv J ((isUnit_iff_isUnit_det _).mp hj),one_mulVec]
  dsimp only
  rw [← mulVec_mulVec,dotProduct_mulVec _ Jᵀ,← mulVec_transpose,transpose_transpose,he]

theorem point_elimination (B : ℝ) (P : V3) (R : Fin (n+1) → M3) (C α δ : Fin (n+1) → V3)
    (r : V (n+1)) (hb : 0 < B) (hr : ∀ i, Proper (R i)) (hz : ∀ i, 0 < view P R C i 2) :
    let J := rows B P R C
    let b := J⁻¹ *ᵥ r
    let W := Jᵀ * J
    let K := diff n * W⁻¹ * (diff n)ᵀ
    let a := diff n *ᵥ b + stack (edgeAction P C α δ)
    let e := fun p => r + J *ᵥ (stack (motion P C α δ) + stack (n := n+1) (fun _ => p))
    W.PosDef ∧ K.PosDef ∧ W⁻¹ = J⁻¹ * J⁻¹ᵀ ∧
    (∀ x, diff n *ᵥ x = a ↔ ∃ p, x = lifted P C α δ b p) ∧
    (∃ x, diff n *ᵥ x = a ∧ x ⬝ᵥ W *ᵥ x = a ⬝ᵥ K⁻¹ *ᵥ a ∧
      ∀ y, diff n *ᵥ y = a → x ⬝ᵥ W *ᵥ x ≤ y ⬝ᵥ W *ᵥ y) ∧
    ∃ p, e p ⬝ᵥ e p = a ⬝ᵥ K⁻¹ *ᵥ a ∧ ∀ q, e p ⬝ᵥ e p ≤ e q ⬝ᵥ e q := by
  let J := rows B P R C
  let b := J⁻¹ *ᵥ r
  let W := Jᵀ * J
  let a := diff n *ᵥ b + stack (edgeAction P C α δ)
  let K := diff n * W⁻¹ * (diff n)ᵀ
  let x := W⁻¹ *ᵥ (diff n)ᵀ *ᵥ K⁻¹ *ᵥ a
  obtain ⟨hj,hw⟩ := regular B P R C hb hr hz
  obtain ⟨hx,hc,ho⟩ := minimum W hw a
  have hf := fiber_motion P C α δ b
  obtain ⟨p,hp⟩ := (hf x).mp hx
  let e := fun p => r + J *ᵥ (stack (motion P C α δ) + stack (n := n+1) (fun _ => p))
  have he (q : V3) : e q ⬝ᵥ e q =
      lifted P C α δ b q ⬝ᵥ W *ᵥ lifted P C α δ b q := by
    unfold lifted
    rw [add_assoc]
    exact residual_cost J hj r _
  refine ⟨hw,laplace W hw,by rw [Matrix.mul_inv_rev,transpose_nonsing_inv],hf,
    ⟨x,hx,hc,ho⟩,p,?_,fun q => ?_⟩
  · exact (he p).trans (hp ▸ hc : lifted P C α δ b p ⬝ᵥ W *ᵥ lifted P C α δ b p = _)
  · change e p ⬝ᵥ e p ≤ e q ⬝ᵥ e q
    rw [he,he,← hp]
    exact ho _ ((hf _).mpr ⟨q,rfl⟩)
end OSG.Tracks
