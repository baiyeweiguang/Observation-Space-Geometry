import OSGFull.RefRankLeft
open Matrix ObsGeom Filter Module Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem contracted {I J N : Type} [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I N ℝ) (B : Matrix I J ℝ) (hs : Function.Surjective B.mulVec) :
    (Aᵀ * B).rank = A.rank := by
  have he : LinearMap.range (Aᵀ * B).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨B *ᵥ v,mulVec_mulVec v Aᵀ B⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨w,rfl⟩ := hs v
      exact ⟨w,(mulVec_mulVec w Aᵀ B).symm⟩
  rw [← Matrix.rank_transpose A,Matrix.rank,he,Matrix.rank]

variable {K P : Type} [Fintype K] [Fintype P] [DecidableEq K] [DecidableEq P]
  {s : Scene K P} {z : Params K → Points P} {F : Params K → ℝ}

theorem Profile.surj_near (h : Profile s z F) (hs : visible s)
    (he : Exact (orientation s) (sight s)) {J : Type} [Fintype J] (u : J → K)
    (hS : Function.Surjective (side u (orientation s) (sight s)).mulVec) :
    ∀ᶠ x in 𝓝 0, Function.Surjective (pointResponse u z x).mulVec := by
  let H := hessian (orientation s) (sight s)
  have hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp he.2.1.isUnit
  have hm : pointResponse u z 0 = -H⁻¹ * side u (orientation s) (sight s) := by
    ext i j
    rw [pointResponse,Matrix.of_apply,h.solve hs he]
    rfl
  have h₀ : Function.Surjective (pointResponse u z 0).mulVec := by
    rw [hm]
    intro w
    obtain ⟨v,hv⟩ := hS (-(H *ᵥ w))
    refine ⟨v,?_⟩
    rw [← mulVec_mulVec,hv,neg_mulVec,mulVec_neg,neg_neg,mulVec_mulVec,
      nonsing_inv_mul _ hunit,one_mulVec]
  have hiff (M : Matrix (P × Axis) (J × DOF) ℝ) :
      Function.Surjective M.mulVec ↔ LinearIndependent ℝ Mᵀ.col := by
    rw [← Matrix.mulVec_injective_iff,injective_iff_rank,Matrix.rank_transpose,surjective_iff_rank]
  have hc : ContinuousAt (fun x => (pointResponse u z x)ᵀ.col) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have hD := h.smooth.continuousAt_fderiv (by norm_num)
    exact ((continuous_apply i).continuousAt.comp (hD.clm_apply
      (continuousAt_const (y := basisVector (u j.1) j.2))))
  exact (hc.eventually ((hiff _).mp h₀).eventually).mono fun x hx => (hiff _).mpr hx

end OSG.RefRank
