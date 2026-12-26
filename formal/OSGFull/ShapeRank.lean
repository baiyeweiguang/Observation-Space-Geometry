import OSGFull.ShapeDifferential
open Matrix ObsGeom Module
noncomputable section
namespace OSG.Shape
variable {κ : Type} [Fintype κ]

theorem axial (A : M3) (h : Aᵀ = -A) : ∃ w, Pose.skew w = A := by
  have e (r s : Fin 3) : A s r = -A r s := congrFun (congrFun h r) s
  refine ⟨![A 2 1, A 0 2, A 1 0],?_⟩
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Pose.skew] <;>
    first | exact (e _ _).symm | linarith [e 0 0,e 1 1,e 2 2]

def twist (P : Cloud κ) : V3 × V3 →ₗ[ℝ] Cloud κ where
  toFun u j := u.1 ⨯₃ P j + u.2
  map_add' a b := by funext j; simp [map_add];abel
  map_smul' c a := by funext j; simp [map_smul,smul_add]

theorem vanishing (P v : Cloud κ) (hv : fderiv ℝ S P v = 0)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : V3 × (κ → V3) → Y) (hf : DifferentiableAt ℝ f (S P)) :
    HasDerivAt (fun t : ℝ => f (S (P+t • v))) 0 0 := by
  have ha : HasDerivAt (fun t : ℝ => P+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add P
  have hs := (smooth.differentiable (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (by simp)
  rw [hv] at hs
  simpa only [Function.comp_def,map_zero] using hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs (by simp)

theorem from_kernel (P v : Cloud κ) (hn : areaSq (off P o i) (off P o k) ≠ 0)
    (hv : fderiv ℝ S P v = 0) : v ∈ LinearMap.range (twist P) := by
  have hu : IsUnit (F P).det := by rw [F,base,frame_det];exact isUnit_iff_ne_zero.mpr hn
  obtain ⟨D,hD⟩ := dF P v
  have hg : D*(F P)ᵀ+F P*Dᵀ=0 := by
    ext r s
    have h := (hD.mul hD.trans) r s
    simp only [expand,zero_smul,add_zero] at h
    apply h.unique
    apply vanishing P v hv (fun u => gramMatrix u.1 r s)
    fin_cases r <;> fin_cases s <;> simp [gramMatrix] <;> fun_prop
  obtain ⟨w,hw⟩ := axial _ (skew_from_gram _ _ hu hg)
  refine ⟨(w,v o-w ⨯₃ P o),?_⟩
  funext j
  obtain ⟨f,he,hf⟩ := encode j
  have hh : HasDerivAt (fun t : ℝ => off (P+t • v) o j) (off v o j) 0 := by
    simpa [off] using (Pose.affine (P j) (v j)).sub (Pose.affine (P o) (v o))
  have hk := hD.mv hh
  change HasDerivAt (fun t : ℝ => F (P+t • v) *ᵥ off (P+t • v) o j) _ _ at hk
  simp only [he,zero_smul,add_zero] at hk
  have heq := hk.unique (vanishing P v hv f (hf _))
  have hc : w ⨯₃ off P o j = off v o j := by
    rw [← Pose.spin,hw,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_neg,
      neg_eq_iff_add_eq_zero.mpr heq,Matrix.mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]
  change w ⨯₃ P j + (v o - w ⨯₃ P o) = v j
  rw [off,off,map_sub] at hc
  linear_combination (norm := module) hc

theorem kernel (P : Cloud κ) (h : areaSq (off P o i) (off P o k) ≠ 0) :
    LinearMap.ker (fderiv ℝ S P).toLinearMap = LinearMap.range (twist P) := by
  apply le_antisymm (fun v hv => from_kernel P v h hv)
  rintro _ ⟨⟨w,u⟩,rfl⟩
  let q := fun (t : ℝ) (j : Idx κ) => Pose.rot w t *ᵥ P j + t • u
  have hq : HasDerivAt q (twist P (w,u)) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have ha := (Pose.rot_rate w).mv (hasDerivAt_const (0:ℝ) (P j))
    simpa only [mulVec_zero,add_zero,Pose.spin,one_smul] using
      ha.add ((hasDerivAt_id' (0:ℝ)).smul_const u)
  have hs := (smooth.differentiable (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq
    (by funext; simp [q,Pose.rot_zero])
  exact hs.unique ((hasDerivAt_const (0:ℝ) (S P)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ((orbit P (q t) h).mpr
      ⟨_,Pose.rot_proper w t,t • u,fun j => rfl⟩).symm))

theorem dimension (P : Cloud κ) (h : areaSq (off P o i) (off P o k) ≠ 0) :
    finrank ℝ (LinearMap.range (fderiv ℝ S P).toLinearMap) = 3 * Fintype.card (Idx κ) - 6 ∧
    finrank ℝ (LinearMap.ker (fderiv ℝ S P).toLinearMap) = 6 := by
  let D := (fderiv ℝ S P).toLinearMap
  have ha := D.finrank_range_add_finrank_ker
  have hb := Submodule.finrank_le (LinearMap.range D)
  have hc := (twist P).finrank_range_le
  change finrank ℝ (LinearMap.range D) = _ ∧ finrank ℝ (LinearMap.ker D) = _
  rw [show LinearMap.ker D = _ from kernel P h] at ha ⊢
  simp only [Cloud,Idx,finrank_pi_fintype,finrank_prod,Fintype.card_sum,V3,
    Fintype.card_fin,finrank_self,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at ha hb hc ⊢
  omega
end OSG.Shape
