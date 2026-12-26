import OSGFull.Chart
import OSGPath.Origin
open Matrix Filter Set
open scoped Topology
noncomputable section
namespace OSG.Flow
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
variable {f : X n → X m} {a : ℝ × X n}

def objective (f : X n → X m) (y v : X m) (t : ℝ) (x : X n) :=
  ∑ j, (f x j - (y j + t*v j))^2/2

theorem strict_directional_test (E H K : ℝ → ℝ)
    (hE : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt E (H t) t)
    (hH : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt H (K t) t)
    (hz : H 0 = 0) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < K t) : E 0 < E 1 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope E H zero_lt_one
    (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht => hE t (Ioo_subset_Icc_self ht))
  have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2.le
  obtain ⟨u,hu,hh⟩ := exists_hasDerivAt_eq_slope H K ht.1
    (fun u hu => (hH u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => hH u (hsub (Ioo_subset_Icc_self hu)))
  rw [hz,sub_zero,sub_zero] at hh
  have hk := hp u (hsub (Ioo_subset_Icc_self hu))
  rw [hh] at hk
  have ht' := (lt_div_iff₀ ht.1).mp hk
  rw [sub_zero,div_one] at he
  linarith

theorem cs {ι X : Type} [TopologicalSpace X] {x : X} (s : Finset ι)
    (F : ι → X → ℝ) (h : ∀ i, ContinuousAt (F i) x) :
    ContinuousAt (fun p => ∑ i ∈ s, F i p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h i).add ih

theorem open_quadratic (y v : X m) (hf : ContDiffAt ℝ 4 f a.2)
    (hp : (A f y v a).PosDef) :
    ∀ᶠ p in 𝓝 a, ∀ d : X n, d ≠ 0 → 0 < d ⬝ᵥ A f y v p *ᵥ d := by
  let F := fun p : (ℝ × X n) × X n =>
    p.2 ⬝ᵥ (fderiv ℝ (G f y v) p.1 (0,p.2))
  let U := {p | 0 < F p}
  have hsub : {a} ×ˢ Metric.sphere (0:X n) 1 ⊆ interior U := by
    rintro ⟨u,d⟩ ⟨(rfl : u = a),hd⟩
    have hd' : d ≠ 0 := by
      intro e
      rw [e] at hd
      simp at hd
    have hpos : 0 < F (u,d) := by
      dsimp [F]
      rw [stateDerivative hf]
      simpa using hp.dotProduct_mulVec_pos hd'
    have hgc := ((smoothG hf y v).fderiv_right (m := 2) (by norm_num)).continuousAt
    have hder : ContinuousAt (fun p : (ℝ × X n) × X n =>
        fderiv ℝ (G f y v) p.1 (0,p.2)) (u,d) :=
      (hgc.comp (x := (u,d)) continuousAt_fst).clm_apply (continuousAt_const.prodMk_nhds continuousAt_snd)
    have hc : ContinuousAt F (u,d) := by
      unfold F dotProduct
      refine cs Finset.univ (fun (i : n) (p : (ℝ × X n) × X n) => p.2 i * (fderiv ℝ (G f y v) p.1 (0,p.2)) i) ?_
      intro i
      have hse : ContinuousAt (fun p : (ℝ × X n) × X n => p.2) (u,d) := continuousAt_snd
      exact (continuousAt_pi.mp hse i).mul (continuousAt_pi.mp hder i)
    exact mem_interior_iff_mem_nhds.mpr (continuousAt_const.eventually_lt hc hpos)
  obtain ⟨V,W,ho,_,hV,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:X n) 1) isOpen_interior hsub
  have hh : ∀ᶠ p : ℝ × X n in 𝓝 a, ContDiffAt ℝ 4 f p.2 :=
    continuousAt_snd.eventually (hf.eventually (by norm_num))
  filter_upwards [ho.mem_nhds (hV (mem_singleton a)),hh] with p h1 h2
  intro d hd
  have h : ‖d‖⁻¹ • d ∈ Metric.sphere (0:X n) 1 := by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hd
  have hv : 0 < F (p,‖d‖⁻¹ • d) := show (p,‖d‖⁻¹ • d) ∈ U from interior_subset (hVW ⟨h1,hW h⟩)
  dsimp [F] at hv
  rw [stateDerivative h2,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hv (by positivity)) (by positivity)

theorem local_minimum (y v : X m) (hf : ContDiffAt ℝ 4 f a.2) (hg : G f y v a = 0)
    (hp : ∀ᶠ p in 𝓝 a, ∀ d : X n, d ≠ 0 → 0 < d ⬝ᵥ A f y v p *ᵥ d) :
    ∀ᶠ z in 𝓝 a.2, z ≠ a.2 → objective f y v a.1 a.2 < objective f y v a.1 z := by
  let t := a.1
  let x := a.2
  have hc : ContinuousAt (fun z => (t,z)) x := continuousAt_const.prodMk_nhds continuousAt_id
  have hu := (hf.eventually (by norm_num)).and (hc.eventually hp)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds x hδ] with z hz hn
  let d := z-x
  let u := fun s : ℝ => x + s • d
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    hball ((convex_ball x δ).add_smul_sub_mem (Metric.mem_ball_self hδ) hz hs)
  have hd (s : ℝ) : HasDerivAt u d s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add x
  let E := fun s => objective f y v t (u s)
  let H := fun s => G f y v (t,u s) ⬝ᵥ d
  let K := fun s => d ⬝ᵥ A f y v (t,u s) *ᵥ d
  have h1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt E (H s) s := by
    obtain ⟨hj,_⟩ := chains (f := f) (hb s hs).1 (hd s)
    have hu' := Path.final_derivative (fun r => J f (u r)) (f ∘ u) (y+t • v) 0 s d hj
    unfold Path.finalLoss Path.grad Path.residual at hu'
    simpa [E,H,G,objective,Pi.smul_apply,Pi.add_apply] using hu'
  have h2 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt H (K s) s := by
    have hu' : HasDerivAt (fun r => (t,u r)) (0,d) s := by
      simpa using ((hasDerivAt_const s t).hasFDerivAt.prodMk (hd s).hasFDerivAt).hasDerivAt
    have hf' : ContDiffAt ℝ 4 f (t,u s).2 := (hb s hs).1
    have he := ((smoothG hf' y v).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hu'
    rw [stateDerivative hf'] at he
    have he' := Curvature.pairing (fun r => G f y v (t,u r)) (fun _ => d)
      _ (0:X n) s (hasDerivAt_pi.mp he) (fun j => hasDerivAt_const s (d j))
    rw [dotProduct_zero,add_zero,dotProduct_comm] at he'
    exact he'
  have h0 : H 0 = 0 := by
    have e : G f y v (t,x) = 0 := hg
    simp [H,u,e]
  have h3 := strict_directional_test E H K h1 h2 h0 (fun s hs =>
    (hb s hs).2 d (sub_ne_zero.mpr hn))
  simpa [E,u,d,t,x] using h3
end OSG.Flow
