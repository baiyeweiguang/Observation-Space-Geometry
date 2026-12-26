import OSGFull.MixedBoundPositive
import OSGFull.MixedBoundTaylor
open Filter Set Metric OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}


theorem strong_interval (f g b : ℝ → ℝ) (L : ℝ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (b t) t) (hz : g 0 = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, L ≤ b t) : f 0 + L / 2 ≤ f 1 := by
  let F := fun t => f t - L * t ^ 2 / 2
  have hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (g t - L * t) t := by
    intro t ht
    have hd : HasDerivAt (fun s => L * s ^ 2 / 2) (L * t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul L).div_const 2 using 1
      norm_num
      ring
    exact (hf t ht).sub hd
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun t => g t - L * t) zero_lt_one
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF s (Ioo_subset_Icc_self hs))
  obtain ⟨s,hs,he'⟩ := exists_hasDerivAt_eq_slope g b ht.1
    (fun s hs => (hg s ⟨hs.1,hs.2.trans ht.2.le⟩).continuousAt.continuousWithinAt)
    (fun s hs => hg s ⟨hs.1.le,(hs.2.trans ht.2).le⟩)
  rw [hz,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he'
  have h := mul_le_mul_of_nonneg_right (hb s ⟨hs.1.le,(hs.2.trans ht.2).le⟩) ht.1.le
  simp [F] at he
  linarith

theorem minimum (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) (x : X) (y : Y)
    (Z : Set (Coord r)) (hc : Convex ℝ Z)
    (hh : ∀ w ∈ Z, ContDiffAt ℝ ∞ U (x,w) ∧ ContDiffAt ℝ ∞ V (w,y) ∧ Curvature U V x y w)
    (z : Coord r) (hz : z ∈ Z) (hs : ∀ h,
      fderiv ℝ U (x,z) (0,h) + fderiv ℝ V (z,y) (h,0) = 0)
    (w : Coord r) (hw : w ∈ Z) :
    U (x,z) + V (z,y) + (∑ i, (w i - z i) ^ 2) / 4 ≤ U (x,w) + V (w,y) := by
  let d := w-z
  let u (t : ℝ) := (x,z) + t • ((0,d) : X × Coord r)
  let v (t : ℝ) := (z,y) + t • ((d,0) : Coord r × Y)
  let f := fun t => U (u t) + V (v t)
  let g := fun t => fderiv ℝ U (u t) (0,d) + fderiv ℝ V (v t) (d,0)
  let b := fun t => fderiv ℝ (fderiv ℝ U) (u t) (0,d) (0,d) +
    fderiv ℝ (fderiv ℝ V) (v t) (d,0) (d,0)
  have eu (t : ℝ) : u t = (x,z + t • d) := by simp [u,Prod.smul_mk,Prod.mk_add_mk]
  have ev (t : ℝ) : v t = (z + t • d,y) := by simp [v,Prod.smul_mk,Prod.mk_add_mk]
  have hpath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hh _ (hc.add_smul_sub_mem hz hw ht)
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 U (u t) := by
    rw [eu]
    exact (hpath t ht).1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 V (v t) := by
    rw [ev]
    exact (hpath t ht).2.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    have h₁ := ((hu t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (affine_deriv (x,z) (0,d) t)
    have h₂ := ((hv t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (affine_deriv (z,y) (d,0) t)
    exact h₁.add h₂
  have hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (b t) t := by
    intro t ht
    exact (affine_twice U (x,z) (0,d) t (hu t ht)).add
      (affine_twice V (z,y) (d,0) t (hv t ht))
  have h0 : g 0 = 0 := by simpa only [g,u,v,zero_smul,add_zero] using hs d
  have hb : ∀ t ∈ Icc (0:ℝ) 1, (∑ i, d i ^ 2) / 2 ≤ b t := by
    intro t ht
    dsimp only [b]
    rw [eu,ev]
    exact (hpath t ht).2.2 d
  have hmin := strong_interval f g b _ hf hg h0 hb
  rw [div_div] at hmin
  norm_num at hmin
  simpa [f,eu,ev,d] using hmin

end OSG.Normal
