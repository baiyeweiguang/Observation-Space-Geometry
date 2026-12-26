import OSGFull.MixedBoundBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


theorem step (f g : ℝ → ℝ) (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Icc (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨t,Ioo_subset_Icc_self ht,by simpa using he.symm⟩

theorem affine_deriv (x d : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • d) d t := by
  simpa using (((hasDerivAt_id' t).smul_const d).const_add x)

theorem derivative_eval {g : ℝ → X →L[ℝ] ℝ} {g' : X →L[ℝ] ℝ} {a : ℝ}
    (h : HasDerivAt g g' a) (v : X) :
    HasDerivAt (fun t => g t v) (g' v) a := by
  simpa only [map_zero,add_zero] using h.clm_apply (hasDerivAt_const a v)

theorem rectangle (K : X × Y → ℝ) (x dx : X) (y dy : Y)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ContDiffAt ℝ 2 K (x + s • dx,y + t • dy)) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      K (x+dx,y+dy) - K (x,y+dy) - (K (x+dx,y) - K (x,y)) =
        mixed K (x + s • dx,y + t • dy) dx dy := by
  let F := fun a (t : ℝ) => K (a,y + t • dy)
  let G := fun a (t : ℝ) => fderiv ℝ K (a,y + t • dy) (0,dy)
  have hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (F (x + s • dx)) (G (x + s • dx) t) t := by
    intro s hs t ht
    have hh := ((h s hs t ht).differentiableAt (by norm_num)).hasFDerivAt
    have hp : HasDerivAt (fun r : ℝ => (x + s • dx,y + r • dy)) (0,dy) t := by
      simpa [Prod.smul_mk,Prod.mk_add_mk] using affine_deriv (x + s • dx,y) (0,dy) t
    exact hh.comp_hasDerivAt t hp
  have h₁ := hd 1 (right_mem_Icc.mpr zero_le_one)
  have h₀ := hd 0 (left_mem_Icc.mpr zero_le_one)
  simp only [one_smul,zero_smul,add_zero] at h₁ h₀
  obtain ⟨t,ht,hn⟩ := step (F (x+dx) - F x) (fun t => G (x+dx) t - G x t)
    (fun t ht => (h₁ t ht).sub (h₀ t ht))
  have hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun r : ℝ => G (x + r • dx) t)
      (mixed K (x + s • dx,y + t • dy) dx dy) s := by
    intro s hs
    have hh := (((h s hs t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hp : HasDerivAt (fun r : ℝ => (x + r • dx,y + t • dy)) (dx,0) s := by
      simpa [Prod.smul_mk,Prod.mk_add_mk] using affine_deriv (x,y + t • dy) (dx,0) s
    rw [mixed_apply]
    have hh' : HasDerivAt (fun r => fderiv ℝ K (x + r • dx,y + t • dy))
        (fderiv ℝ (fderiv ℝ K) (x + s • dx,y + t • dy) (dx,0)) s :=
      HasFDerivAt.comp_hasDerivAt s hh hp
    exact derivative_eval hh' (0,dy)
  obtain ⟨s,hs,he⟩ := step _ _ hg
  simp only [one_smul,zero_smul,add_zero] at he
  refine ⟨s,hs,t,ht,?_⟩
  simpa [F] using hn.trans he

end OSG.MixedBound
