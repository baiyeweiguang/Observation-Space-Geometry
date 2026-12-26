import OSGPath.Flow
import OSGPath.Curvature

noncomputable section
open Matrix Filter
open scoped Topology
namespace OSG.Flow
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

def DJ (f : X n → X m) (x d : X n) : Matrix m n ℝ :=
  Matrix.of fun j i => (K f x j *ᵥ d) i

theorem acceleration {f : X n → X m} {x : ℝ → X n} (v : X m)
    (hf : ContDiffAt ℝ 4 f (x 0)) (hx : ContDiffAt ℝ 3 x 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), G f (f (x 0)) v (t,x t) = 0) :
    let d := deriv x 0
    let a := deriv (deriv x) 0
    let H := J f (x 0)
    let D := DJ f (x 0) d
    Hᵀ *ᵥ (H *ᵥ a + D *ᵥ d) = -(2:ℝ) • (Dᵀ *ᵥ (H *ᵥ d - v)) := by
  let j := fun t => J f (x t)
  let D := fun t => DJ f (x t) (deriv x t)
  let s := Path.residual (f ∘ x) (f (x 0)) v
  let ds := fun t => j t *ᵥ deriv x t - v
  have hxs := (hx.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))
  have hda : HasDerivAt (deriv x) (deriv (deriv x) 0) 0 :=
    (hxs.differentiableAt (by norm_num)).hasDerivAt
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 4 f (x t) ∧ ContDiffAt ℝ 3 x t :=
    (hx.continuousAt.eventually (hf.eventually (by norm_num))).and (hx.eventually (by norm_num))
  have hJ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l i, HasDerivAt (fun u => j u l i) (D t l i) t := by
    filter_upwards [ht] with t h
    exact (chains h.1 (h.2.differentiableAt (by norm_num)).hasDerivAt).2
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l, HasDerivAt (fun u => s u l) (ds t l) t := by
    filter_upwards [ht] with t h
    intro l
    have he := (chains h.1 (h.2.differentiableAt (by norm_num)).hasDerivAt).1 l
    simpa only [one_mul,zero_add] using he.fun_sub
      ((hasDerivAt_const t (f (x 0) l)).fun_add ((hasDerivAt_id' t).mul_const (v l)))
  have hdd (l : m) : HasDerivAt (fun u => ds u l)
      ((j 0 *ᵥ deriv (deriv x) 0 + D 0 *ᵥ deriv x 0) l) 0 := by
    have hxd (i : n) : HasDerivAt (fun u => deriv x u i) (deriv (deriv x) 0 i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hda
    have h := (Curvature.pairing (fun u => j u l) (deriv x) (D 0 l) _
      0 (hJ.self_of_nhds l) hxd).sub_const (v l)
    rw [add_comm] at h
    exact h
  have he (l : m) (i : n) : DifferentiableAt ℝ (fun t => D t l i) 0 := by
    have hji : ContDiffAt ℝ 3 (fun t => j t l i) 0 :=
      (show ContDiffAt ℝ 3 (fun z => J f z l i) (x 0) from smoothJ (a := (0,x 0)) hf l i).comp 0 hx
    have ht' : (fun t => D t l i) =ᶠ[𝓝 0] deriv (fun t => j t l i) :=
      hJ.mono fun t h => (h l i).deriv.symm
    have hd : ContDiffAt ℝ 2 (deriv (fun t => j t l i)) 0 :=
      (hji.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact (hd.differentiableAt (by norm_num)).congr_of_eventuallyEq ht'
  have h0 : s 0 = 0 := by funext l; simp [s,Path.residual]
  funext i
  have e := Curvature.acceleration (fun t l => j t l i) s (fun t l => D t l i) ds
    (fun l => deriv (fun t => D t l i) 0) (j 0 *ᵥ deriv (deriv x) 0 + D 0 *ᵥ deriv x 0) 0
    (hJ.mono fun _ h l => h l i) hs (fun l => (he l i).hasDerivAt) hdd h0
    (hg.mono fun _ h => congrFun h i)
  change (fun l => j 0 l i) ⬝ᵥ _ = (-2:ℝ) * ((fun l => D 0 l i) ⬝ᵥ ds 0)
  rw [neg_mul,eq_neg_iff_add_eq_zero]
  exact e
end OSG.Flow
