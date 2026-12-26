import OSGFull.CameraBlock
open OSG.Border
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OSG.SmoothImage
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def analyticSurface (F : X × Z → Z) (x : X) (z : Z) (W : Set Z) : Prop :=
  let A := fderiv ℝ F (x,z)
  ∃ c : X → ℝ, ∃ V ∈ 𝓝 z, V ⊆ W ∧ c x = 0 ∧ ContDiffAt ℝ ω c x ∧ fderiv ℝ c x ≠ 0 ∧
    (∀ᶠ u in 𝓝 x, c u = 0 ↔ ∃ v ∈ V, F (u,v) = 0) ∧
    ∀ l : Z →L[ℝ] ℝ, l ≠ 0 → (∀ v, l (restricted A v) = 0) →
      ∃ a : ℝ, a ≠ 0 ∧ ∀ d, l (A (d,0)) = a * fderiv ℝ c x d

set_option maxHeartbeats 600000 in
theorem analytic_hypersurface (F : X × Z → Z) (x : X) (z e : Z) (p : Z →L[ℝ] ℝ)
    (hg : gauge F e) (he : p e = 1) (h₀ : F (x,z) = 0) (hf : ContDiffAt ℝ ω F (x,z))
    (hr : finrank ℝ (LinearMap.range (restricted (fderiv ℝ F (x,z))).toLinearMap) + 1 =
      finrank ℝ Z) (ha : Function.Surjective (fderiv ℝ F (x,z))) (W : Set Z) (hW : W ∈ 𝓝 z) : analyticSurface F x z W := by
  let A := fderiv ℝ F (x,z)
  have hd : HasFDerivAt F A (x,z) := (hf.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨l,hln,hl⟩ := left_kernel _ hr
  obtain ⟨u,hu⟩ := normal_nonzero _ l ha hln hl
  let w := A (u,0)
  let G := fun a : X × Z => F a + (p a.2-p z) • w
  let D := addColumn A p w
  have hG : G (x,z) = 0 := by simp [G,h₀]
  have hgd : HasFDerivAt G D (x,z) := by
    have h := (p.hasFDerivAt.comp (x,z) (hasFDerivAt_snd (𝕜 := ℝ))).sub_const (p z)
    exact hd.add (h.smul_const w)
  have hgc : ContDiffAt ℝ ω G (x,z) :=
    hf.add (((p.contDiff.contDiffAt.comp _ contDiffAt_snd).sub contDiffAt_const).smul contDiffAt_const)
  have hi := invertible A p w e l (vertical hg h₀ hd) he hu hl hr
  have h : IsContDiffImplicitAt ω G D (x,z) := ⟨hgd,hgc,hi,by simp⟩
  let f := h.implicitFunction
  let c := fun t => p (f t)-p z
  have hun : ∀ᶠ a in 𝓝 (x,z), G a = 0 → f a.1 = a.2 := by
    have hh : ∀ᶠ a in 𝓝 (x,z), h.implicitFunctionData.implicitFunction a.1 (G a) = a :=
      h.implicitFunctionData.implicitFunction_apply_image
    filter_upwards [hh] with a ha hza
    unfold f
    rw [h.implicitFunction_def]
    change (h.implicitFunctionData.implicitFunction a.1 (G (x,z))).2 = a.2
    rw [hG,← hza,ha]
  have hfx : f x = z := hun.self_of_nhds hG
  have hs : ∀ᶠ t in 𝓝 x, G (t,f t)=0 := by
    have hh := h.apply_implicitFunction
    rw [hG] at hh
    exact hh
  have hc : ContDiffAt ℝ ω f x := h.contDiffAt_implicitFunction
  have hcc : ContDiffAt ℝ ω c x := (p.contDiff.contDiffAt.comp _ hc).sub contDiffAt_const
  let N := fun a : X × Z => (a.1,a.2 + (p z - p a.2) • e)
  have hn : ContinuousAt N (x,z) := by unfold N;fun_prop
  have hz : Tendsto N (𝓝 (x,z)) (𝓝 (x,z)) := by
    simpa only [ContinuousAt,show N (x,z) = (x,z) by simp [N]] using hn
  have hh : ∀ᶠ a in 𝓝 (x,z), F a = 0 → c a.1 = 0 := by
    filter_upwards [hz.eventually hun] with a ht ha
    have heq : G (N a) = 0 := by
      simp only [G,N,hg _ _ _ ha,map_add,map_smul,he,smul_eq_mul,mul_one,
        add_sub_cancel,sub_self,zero_smul,add_zero]
    have hq : f a.1 = a.2 + (p z - p a.2) • e := ht heq
    simp [c,hq,he]
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hh
  have hd' := (hc.differentiableAt (by simp)).hasFDerivAt
  have hgdf : HasFDerivAt G D (id x,f x) := by simpa only [id,hfx] using hgd
  have heq := hgdf.comp x ((hasFDerivAt_id x).prodMk hd')
  have hh' := heq.unique ((hasFDerivAt_const (0:Z) x (𝕜 := ℝ)).congr_of_eventuallyEq hs)
  have dc : fderiv ℝ c x = p.comp (fderiv ℝ f x) :=
    ((p.hasFDerivAt.comp x hd').sub_const (p z)).fderiv
  have formula (b : Z →L[ℝ] ℝ) (hb : ∀ v, b (restricted A v) = 0) (d : X) :
      b (A (d,0)) = -b w * fderiv ℝ c x d := by
    have h1 : A (d,fderiv ℝ f x d) + (p (fderiv ℝ f x d)) • w = 0 :=
      DFunLike.congr_fun hh' d
    rw [show (d,fderiv ℝ f x d) = (d,(0:Z)) + (0,fderiv ℝ f x d) by simp,map_add] at h1
    have h2 := congrArg b h1
    have h3 : b (A (0,fderiv ℝ f x d)) = 0 := hb _
    rw [map_add,map_add,h3,map_smul,smul_eq_mul,map_zero] at h2
    rw [dc,ContinuousLinearMap.comp_apply]
    linarith
  refine ⟨c,V ∩ W,inter_mem hV hW,Set.inter_subset_right,by simp [c,hfx],hcc,?_,?_,?_⟩
  · intro hzero
    have hc' := formula l hl u
    rw [hzero,ContinuousLinearMap.zero_apply,mul_zero] at hc'
    exact hu hc'
  · have hv : ∀ᶠ t in 𝓝 x, f t ∈ V ∩ W := hc.continuousAt (by rw [hfx];exact inter_mem hV hW)
    filter_upwards [hU,hv,hs] with t ht ht' hs'
    constructor
    · intro hh
      refine ⟨f t,ht',?_⟩
      change F (t,f t) + c t • w = 0 at hs'
      simpa only [hh,zero_smul,add_zero] using hs'
    · rintro ⟨v,hv,hz⟩
      exact hsub (show (t,v) ∈ U ×ˢ V from ⟨ht,hv.1⟩) hz
  · intro b bn hb
    refine ⟨-b w,?_,formula b hb⟩
    obtain ⟨a,ha'⟩ := normal_nonzero A b ha bn hb
    intro hzero
    exact ha' (by rw [formula b hb,hzero,zero_mul])

open Matrix ObsGeom OSG.Four

set_option maxHeartbeats 1000000 in
theorem shape_analytic : ContDiff ℝ ω shape := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [shape,code,off,cross_apply,dotProduct,Fin.sum_univ_succ] <;> fun_prop

theorem cloud_analytic (i : Fin 3) : ContDiff ℝ ω (fun a => cloud a i) := by
  refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
  fin_cases k <;> simp [cloud,liftRay] <;> fun_prop

theorem f_analytic : ContDiff ℝ ω F := by
  refine contDiff_pi.mpr fun k => ?_
  exact (contDiff_pi.mp (shape_analytic.comp (cloud_analytic 0)) (pair k).2).sub
    (contDiff_pi.mp (shape_analytic.comp (cloud_analytic (pair k).1.succ)) (pair k).2)

theorem local_equation (x : Pixel) (z : Depth) (h : regular (x,z)) (h₀ : compatible (x,z))
    (hr : finrank ℝ (LinearMap.range (restricted (fderiv ℝ F (x,z))).toLinearMap) = 11)
    (ha : finrank ℝ (LinearMap.range (fderiv ℝ F (x,z)).toLinearMap) = 12) :
    let A := fderiv ℝ F (x,z)
    ∃ c : Pixel → ℝ, ∃ V ∈ 𝓝 z, c x = 0 ∧ ContDiffAt ℝ ω c x ∧ fderiv ℝ c x ≠ 0 ∧
      (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ c u ∧ fderiv ℝ c u ≠ 0) ∧
      (∀ᶠ u in 𝓝 x, c u = 0 ↔ ∃ v ∈ V, compatible (u,v)) ∧
      ∀ l : Depth →L[ℝ] ℝ, l ≠ 0 → (∀ v, l (restricted A v) = 0) →
        ∃ a : ℝ, a ≠ 0 ∧ ∀ d, l (A (d,0)) = a * fderiv ℝ c x d := by
  have hdim : finrank ℝ Depth = 12 := by simp [Depth,Index]
  have ds : Function.Surjective (fderiv ℝ F (x,z)).toLinearMap :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (ha.trans hdim.symm))
  let p : Depth →L[ℝ] ℝ := ContinuousLinearMap.proj (0,0)
  obtain ⟨U,hU,W,hW,hinc⟩ := mem_nhds_prod_iff.mp (regular_open h)
  obtain ⟨c,V,hV,hsub,hc,hd,hne,hf,hn⟩ :=
    analytic_hypersurface F x z _ p scaling rfl ((lift _ h).mpr h₀) f_analytic.contDiffAt
      (by rw [hr,hdim]) ds W hW
  have hreg : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ c u ∧ fderiv ℝ c u ≠ 0 := by
    filter_upwards [hd.eventually (by simp),
      (hd.continuousAt_fderiv (by simp)).eventually_ne hne] with u hu hu'
    exact ⟨hu.of_le (by simp),hu'⟩
  refine ⟨c,V,hV,hc,hd,hne,hreg,?_,hn⟩
  filter_upwards [hf,hU] with u hu hu'
  rw [hu]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  exact lift _ (hinc (show (u,v) ∈ U ×ˢ W from ⟨hu',hsub hv⟩))

end OSG.SmoothImage
