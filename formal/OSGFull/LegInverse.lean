import OSGFull.LegMin
noncomputable section
open OSG.Flow Filter Set Matrix
open scoped Topology
namespace OSG.Leg
variable {n : Type} [Fintype n] [DecidableEq n]
variable {S : X n → ℝ} {K : Set (X n)} {p : X n} {g : X n → X n}

theorem stable (h : Regular S K) (hg : ∀ q, g q ∈ K ∧ IsMinOn (tilt S q) K (g q))
    (hi : g p ∈ interior K) : ContinuousAt g p := by
  apply tendsto_def.mpr
  intro T hT
  let V := interior T
  let U := {z : X n × X n | tilt S z.1 (g p) < tilt S z.1 z.2}
  have hsub : {p} ×ˢ (K \ V) ⊆ interior U := by
    rintro ⟨q,x⟩ ⟨(rfl : q=p),hx,hne⟩
    have e : x ≠ g q := by
      intro he
      exact hne (he.symm ▸ mem_interior_iff_mem_nhds.mpr hT)
    have he := unique h hi (hg q).2 hx e
    have cp : ContinuousAt (fun z : X n × X n => pair z.1) (q,x) :=
      pair.continuous.continuousAt.comp continuousAt_fst
    have ca : ContinuousAt (fun z : X n × X n => tilt S z.1 (g q)) (q,x) :=
      continuousAt_const.add (cp.clm_apply continuousAt_const)
    have cb : ContinuousAt (fun z : X n × X n => tilt S z.1 z.2) (q,x) :=
      ((h.diff _ hx).continuousAt.comp continuousAt_snd).add (cp.clm_apply continuousAt_snd)
    exact mem_interior_iff_mem_nhds.mpr (ca.eventually_lt cb he)
  obtain ⟨A,D,ha,_,ha',hd',he⟩ := generalized_tube_lemma isCompact_singleton
    (h.compact.diff (show IsOpen V from isOpen_interior)) isOpen_interior hsub
  filter_upwards [ha.mem_nhds (ha' (mem_singleton p))] with q hq
  change g q ∈ T
  apply interior_subset
  by_contra hn
  have bad : (q,g q) ∈ U := interior_subset (he ⟨hq,hd' ⟨(hg q).1,hn⟩⟩)
  exact (isMinOn_iff.mp (hg q).2 _ (hg p).1).not_gt bad

theorem inverse (h : Regular S K) (hg : ∀ q, g q ∈ K ∧ IsMinOn (tilt S q) K (g q))
    (hi : g p ∈ interior K) :
    DifferentiableAt ℝ g p ∧
      ∀ d, fderiv ℝ g p d = -((J (row S) (g p))⁻¹ *ᵥ d) := by
  have hc := stable h hg hi
  have hx := (hg p).1
  have hs := h.twice _ hx
  let f := -row S
  let L := fderiv ℝ f (g p)
  let W := J (row S) (g p)
  have hw : IsUnit W := (h.pos _ hx).isUnit
  have e (d : X n) : L d = -(W *ᵥ d) := by
    unfold L f W
    rw [hs.hasFDerivAt.neg.fderiv,applied_J _ _ _ hs]
    rfl
  have hj : Function.Injective L.toLinearMap := by
    intro u v he
    change L u = L v at he
    rw [e,e] at he
    exact (mulVec_injective_iff_isUnit.mpr hw) (neg_injective he)
  let E := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  have ht : ∀ᶠ q in 𝓝 p, f (g q) = q := by
    filter_upwards [hc.eventually (isOpen_interior.mem_nhds hi)] with q hq
    exact (congrArg Neg.neg (station h hq (hg q).2)).trans (neg_neg q)
  have hd : HasFDerivAt g (E.symm : X n →L[ℝ] X n) p :=
    HasFDerivAt.of_local_left_inverse (f' := E) hc (hs.neg.hasFDerivAt) ht
  refine ⟨hd.differentiableAt,fun d => ?_⟩
  have he : L (E.symm d) = d := E.apply_symm_apply d
  rw [e] at he
  rw [hd.fderiv]
  change E.symm d = -(W⁻¹ *ᵥ d)
  apply mulVec_injective_iff_isUnit.mpr hw
  rw [mulVec_neg,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hw),one_mulVec]
  simpa only [neg_neg] using congrArg Neg.neg he

end OSG.Leg
