import OSGFull.ProbeDecode
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {d : Rays} {p : Slot} {V : M3} {t : V3} {u v : Depths}

theorem first_rays_span (hd : Full (system d p)) {x : V3} (hx : x ≠ 0) :
    ∃ i, x ⬝ᵥ (d i).1 ≠ 0 := by
  by_contra! h
  let M : M3 := Matrix.of fun i => if i = p.1 then 0 else x
  have hm : M ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_ne p.1
    intro hz
    have e : M j = 0 := congrFun hz j
    change (if j = p.1 then 0 else x) = 0 at e
    exact hx (by simpa [hj] using e)
  have he : annihilates d M := by
    intro i
    have hz : M *ᵥ (d i).1 = 0 := by
      funext j
      simp only [mulVec,M,Matrix.of_apply,Pi.zero_apply]
      split <;> simp [h]
    rw [hz,dotProduct_zero]
  exact pivot_ne hd M he hm (by simp [vector,M])

theorem left_nonzero (hf : Fit d V t u v) (hd : Full (system d p)) (a : V3)
    (ha : t ⨯₃ a ≠ 0) : ((epi d p)ᵀ * epi d p) *ᵥ a ≠ 0 := by
  intro hz
  have hh : epi d p *ᵥ a ≠ 0 := by
    obtain ⟨k,hk,he⟩ := physical_epi hf hd
    rw [he,smul_mulVec,← mulVec_mulVec,spin]
    intro h
    have h0 := (smul_eq_zero.mp h).resolve_left hk
    have h1 := congrArg (Vᵀ.mulVec) h0
    rw [mulVec_mulVec,hf.proper.1,one_mulVec,mulVec_zero] at h1
    exact ha h1
  have he := dot_nonzero3 _ hh
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hz,zero_dotProduct] at he
  exact lt_irrefl _ he

theorem left_perp (hf : Fit d V t u v) (hd : Full (system d p)) (j : Fin 8) :
    t ⬝ᵥ leftRay d p j = 0 := by
  obtain ⟨k,_,he⟩ := physical_epi hf hd
  rw [leftRay,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,he,smul_mulVec,
    ← mulVec_mulVec,spin,cross_self,mulVec_zero,smul_zero,zero_dotProduct]

theorem rank_frame (hf : Fit d V t u v) (hd : Full (system d p))
    (ho : ∀ k, t ⨯₃ (d k).1 ≠ 0) : ∃ j, Regular d p 0 j := by
  have hl (k) : leftRay d p k ≠ 0 := left_nonzero hf hd _ (ho k)
  have ht := dot_nonzero3 _ (baseline_ne hf hd)
  let x := leftRay d p 0
  let y := t ⨯₃ x
  have hy : t ⨯₃ y ≠ 0 := by
    unfold y
    rw [cross_cross_eq_smul_sub_smul',show t ⬝ᵥ x = 0 from left_perp hf hd 0,
      zero_smul,zero_sub,neg_ne_zero]
    exact smul_ne_zero ht.ne' (hl 0)
  obtain ⟨j,hj⟩ := first_rays_span hd (left_nonzero hf hd y hy)
  have hxy : x ⨯₃ leftRay d p j ≠ 0 := by
    intro he
    apply hj
    rw [dotProduct_comm,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
      dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,dotProduct_comm]
    change (t ⨯₃ x) ⬝ᵥ leftRay d p j = 0
    rw [dotProduct_comm,triple_product_permutation,he,dotProduct_zero]
  refine ⟨j,hd,hl,?_⟩
  have hn : dir x ⨯₃ dir (leftRay d p j) ≠ 0 := by
    rw [dir,dir,map_smul,map_smul,LinearMap.smul_apply]
    exact smul_ne_zero (inv_ne_zero (len_pos (hl j)).ne')
      (smul_ne_zero (inv_ne_zero (len_pos (hl 0)).ne') hxy)
  have h := (dot_nonzero3 _ hn).ne'
  rw [cross_dot_cross,dotProduct_comm (dir (leftRay d p j)) (dir x)] at h
  rw [source,frame_det,areaSq,pow_two]
  exact h

end OSG.Probe
