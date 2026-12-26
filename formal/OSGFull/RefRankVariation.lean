import OSGFull.RefRankConditions
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

theorem onto_of_kernel {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f g : X →ₗ[ℝ] Y) (hg : Surjective g) (h : ∀ v, f v = 0 → g v = 0) :
    Surjective f := by
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun {v} hv => h v hv
  have ha := Submodule.finrank_mono hk
  have hb := f.finrank_range_add_finrank_ker
  have hc := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top] at hc
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) (by omega)

variable {K P : Type} [DecidableEq K]

def solo (i : K) : (DOF → ℝ) →ₗ[ℝ] Params K where
  toFun v p := if p.1 = i then v p.2 else 0
  map_add' v w := by
    funext p
    by_cases h : p.1 = i <;> simp [h]
  map_smul' c v := by
    funext p
    by_cases h : p.1 = i <;> simp [h]

theorem solo_entry (s : Scene K P) (i : K) (v : DOF → ℝ) (r : P × K × Fin 2) :
    poseRate s (solo i v) r =
      if r.2.1 = i then (posePixel (fun a => sight s a i) *ᵥ v) (r.1,r.2.2) else 0 := by
  rcases r with ⟨a,j,b⟩
  by_cases h : j = i
  · subst j
    simp [poseRate,solo,mulVec,posePixel,rayMotion]
  · simp [poseRate,solo,h,mulVec,dotProduct]

variable [Fintype K] [Fintype P] [DecidableEq P]
  {s : Scene K P} {z : Params K → Points P} {F : Params K → ℝ}

def deviation (s : Scene K P) (z : Params K → Points P) (i : K) :
    (DOF → ℝ) →ₗ[ℝ] PairData P where
  toFun v r := (fderiv ℝ (jointErrors s) (0,initial s)
    (solo i v,fderiv ℝ z 0 (solo i v))) (r.1,i,r.2)
  map_add' v w := by simp [← Prod.mk_add_mk]; rfl
  map_smul' c v := by simp [← Prod.smul_mk]; rfl

theorem outside_inj (i : K)
    (hS : Surjective (side (fun j : ↥({i}ᶜ : Finset K) => j.val)
      (orientation s) (sight s)).mulVec) (w : Points P)
    (hw : ∀ r : P × K × Fin 2, r.2.1 ≠ i →
      (stack (orientation s) (sight s) *ᵥ w) r = 0) : w = 0 := by
  have hi := (injective_iff_rank (side (fun j : ↥({i}ᶜ : Finset K) => j.val)
    (orientation s) (sight s))ᵀ).mpr
    ((rank_transpose _).trans ((surjective_iff_rank _).mp hS))
  apply hi
  rw [mulVec_zero]
  funext p
  change (block (orientation s) (sight s)).col (p.1.val,p.2) ⬝ᵥ w = 0
  rw [← coupling,mulVec_transpose,← dotProduct_mulVec]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : r.2.1 = p.1.val
  · have hj : p.1.val ≠ i := by simpa only [Finset.mem_compl,Finset.mem_singleton] using p.1.property
    rw [hw r (h.trans_ne hj),mul_zero]
  · rw [pose_entry,if_neg h,zero_mul]

theorem Profile.deviation_surj (h : Profile s z F) (hs : visible s) (i : K)
    (hS : Surjective (side (fun j : ↥({i}ᶜ : Finset K) => j.val)
      (orientation s) (sight s)).mulVec)
    (hp : Surjective (posePixel (fun a => sight s a i)).mulVec) :
    Surjective (deviation s z i) := by
  apply onto_of_kernel _ (posePixel (fun a => sight s a i)).mulVecLin hp
  intro v hv
  let w := fderiv ℝ z 0 (solo i v)
  let r := poseRate s (solo i v) + stack (orientation s) (sight s) *ᵥ w
  have hr : r ⬝ᵥ poseRate s (solo i v) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,j,b⟩ _
    by_cases hj : j = i
    · subst j
      have he := congrFun hv (a,b)
      change fderiv ℝ (jointErrors s) (0,initial s) (solo i v,w) (a,i,b) = 0 at he
      rw [combined_rate hs] at he
      exact mul_eq_zero_of_left he _
    · rw [solo_entry,if_neg hj,mul_zero]
  have he : r = 0 := by
    apply dotProduct_self_eq_zero.mp
    exact (dotProduct_add r _ _).trans (by rw [hr,h.normal hs _ w,add_zero])
  have hw : w = 0 := by
    apply outside_inj i hS
    intro a ha
    have hz := congrFun he a
    simpa only [r,Pi.add_apply,solo_entry,if_neg ha,zero_add,Pi.zero_apply] using hz
  unfold r at he
  rw [hw,mulVec_zero,add_zero] at he
  funext a
  simpa only [solo_entry,if_true,Pi.zero_apply,mulVecLin_apply] using
    congrFun he (a.1,i,a.2)

theorem Profile.realize (h : Profile s z F) (hs : visible s) (i : K)
    (hS : Surjective (side (fun j : ↥({i}ᶜ : Finset K) => j.val)
      (orientation s) (sight s)).mulVec) {r : PairData P}
    (hr : Surjective (augmentedAt s i r).mulVec) :
    ∃ u : Params K, ∀ a k, Tendsto (fun t : ℝ => t⁻¹ *
      errors s (along 0 u t) (z (along 0 u t)) (a,i,k)) (𝓝[≠] 0) (𝓝 (r (a,k))) := by
  obtain ⟨v,hv⟩ := h.deviation_surj hs i hS (posePixel_surj hr) r
  refine ⟨solo i v,fun a k => ?_⟩
  have hd : DifferentiableAt ℝ (jointErrors s) (0,initial s) :=
    (errors_smooth (valid_origin hs)).differentiableAt (by simp)
  have hg := graph_rate (h.smooth.differentiableAt (by norm_num)) (solo i v)
  have ht := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by rw [along_zero,h.origin])
  have hh := (hasDerivAt_pi.mp ht (a,i,k)).tendsto_slope_zero
  rw [← hv]
  simpa only [Function.comp_apply,zero_add,along_zero,h.origin,jointErrors,errors_origin,Pi.zero_apply,
    sub_zero,smul_eq_mul] using hh

end OSG.RefRank
