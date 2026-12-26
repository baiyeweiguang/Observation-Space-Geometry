import OSGFull.TrainLatent
import OSGFull.MixedBoundMinimum
open Filter Set Metric OSG.MixedBound
open scoped Topology
noncomputable section
namespace OSG.Train
variable {I J : Type} {k : ℕ}


theorem upper_taylor {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (S : Set X) (hs : IsCompact S) (hc : Convex ℝ S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 F x) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∀ y ∈ S,
      F y ≤ F x + fderiv ℝ F x (y-x) + L * ‖y-x‖ ^ 2 := by
  obtain ⟨B,hB,hb⟩ := hessian_bound F S hs hf
  refine ⟨B/2,by positivity,?_⟩
  intro x hx y hy
  let d := y-x
  let u (t : ℝ) := x + t • d
  let a := fderiv ℝ F x d
  let f (t : ℝ) := t*a - F (u t)
  let g (t : ℝ) := a - fderiv ℝ F (u t) d
  let b (t : ℝ) := -fderiv ℝ (fderiv ℝ F) (u t) d d
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ S := hc.add_smul_sub_mem hx hy ht
  have h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t := by
    intro t ht
    have h₁ : HasDerivAt (fun t => t*a) a t := by simpa using (hasDerivAt_id' t).mul_const a
    exact h₁.sub (((hf _ (hu t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (affine_deriv x d t))
  have h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (b t) t := by
    intro t ht
    exact (affine_twice F x d t (hf _ (hu t ht))).const_sub a
  have h₀ : g 0 = 0 := by simp [g,u,a]
  have h₃ : ∀ t ∈ Icc (0:ℝ) 1, -(B * ‖d‖ ^ 2) ≤ b t := by
    intro t ht
    let H := fderiv ℝ (fderiv ℝ F) (u t)
    apply neg_le_neg
    calc
      _ ≤ ‖H d d‖ := le_abs_self _
      _ ≤ ‖H d‖ * ‖d‖ := (H d).le_opNorm _
      _ ≤ ‖H‖ * ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
      _ ≤ B * ‖d‖ ^ 2 := by
        rw [sq,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hb _ (hu t ht)) (norm_nonneg _)) (norm_nonneg _)
  have h := OSG.Normal.strong_interval f g b _ h₁ h₂ h₀ h₃
  simp [f,u,d,a] at h
  rw [map_sub]
  linarith

end OSG.Train
