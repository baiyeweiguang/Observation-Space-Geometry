import OSGFull.ChainPolyEnvelope
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem localize (K : Set X) (D : Set Y) (hK : IsCompact K) (hD : IsCompact D)
    (F : X × Y → ℝ) (m : X → ℝ) (p : X) (a : Y)
    (hc : ContinuousOn F (K ×ˢ D)) (hm : ContinuousOn m K)
    (hu : ∀ y ∈ D, F (p,y) = m p → y = a) (P : X × Y → Prop)
    (hP : ∀ᶠ z in 𝓝 (p,a), P z) :
    ∀ᶠ x in 𝓝 p, x ∈ K → ∀ y ∈ D, F (x,y) = m x → P (x,y) := by
  let C := {z : X × Y | z ∈ K ×ˢ D ∧ F z = m z.1}
  have ht : ContinuousOn (fun z : X × Y => m z.1) (K ×ˢ D) :=
    hm.comp continuous_fst.continuousOn fun _ h => h.1
  have hC : IsCompact C := (hK.prod hD).of_isClosed_subset
    ((hK.prod hD).isClosed.isClosed_eq hc ht) (fun _ h => h.1)
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hP
  have hx : p ∈ (Prod.fst '' (C \ V))ᶜ := by
    rintro ⟨⟨x,y⟩,⟨⟨hxy,he⟩,hn⟩,rfl⟩
    exact hn ((hu y hxy.2 he).symm ▸ hv)
  have hi := ((hC.diff ho).image continuous_fst).isClosed.isOpen_compl
  filter_upwards [hi.mem_nhds hx] with x he hx' y hy hxy
  apply hV
  by_contra hn
  exact he ⟨(x,y),⟨⟨⟨hx',hy⟩,hxy⟩,hn⟩,rfl⟩

theorem smooth_value [CompleteSpace X] [FiniteDimensional ℝ Y]
    (K : Set X) (D : Set Y) (hK : IsCompact K) (hD : IsCompact D)
    (F : X × Y → ℝ) (m : X → ℝ) (p : X) (a : Y) (hp : K ∈ 𝓝 p) (ha : D ∈ 𝓝 a)
    (hc : ContinuousOn F (K ×ˢ D)) (hm : ContinuousOn m K)
    (hmin : ∀ x ∈ K, IsLeast ((fun y => F (x,y)) '' D) (m x))
    (h : ContDiffAt ℝ 2 F (p,a)) (c : ℝ) (hc' : 0 < c)
    (hg : ∀ y ∈ D, F (p,a) + c*‖y-a‖^2 ≤ F (p,y)) :
    ContDiffAt ℝ 2 m p := by
  have hu (y) (hy : y ∈ D) (he : F (p,y) = m p) : y = a := by
    have hh : m p ≤ F (p,a) :=
      (hmin p (mem_of_mem_nhds hp)).2 ⟨a,mem_of_mem_nhds ha,rfl⟩
    by_contra hne
    have hv := mul_pos hc' (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hg y hy]
  obtain ⟨g,hga,hs,hs0,hsu⟩ := branch F p a h c hc'
    (by filter_upwards [ha] with y hy; exact hg y hy)
  have hd : ∀ᶠ z : X × Y in 𝓝 (p,a), D ∈ 𝓝 z.2 := by
    have he : ∀ᶠ y in 𝓝 a, D ∈ 𝓝 y := by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ha)] with y hy
      exact mem_interior_iff_mem_nhds.mp hy
    exact (continuous_snd.tendsto (p,a)).eventually he
  have hh := localize K D hK hD F m p a hc hm hu _
    ((h.eventually (by norm_num)).and (hd.and hsu))
  have he : m =ᶠ[𝓝 p] fun x => F (x,g x) := by
    filter_upwards [hp,hh] with x hx hloc
    obtain ⟨y,hy,hv⟩ := (hmin x hx).1
    obtain ⟨hf,hint,hu'⟩ := hloc hx y hy hv
    have hlocal : IsLocalMin (fun u => F (x,u)) y := by
      filter_upwards [hint] with u hu
      exact le_trans hv.le ((hmin x hx).2 ⟨u,hu,rfl⟩)
    have heq : g x = y := hu' (grad_at_min F x y (hf.differentiableAt (by norm_num)) hlocal)
    rw [heq]
    exact hv.symm
  exact (envelope F g p (hga.symm ▸ h) hs hs0).congr_of_eventuallyEq he

end OSG.ChainPoly
