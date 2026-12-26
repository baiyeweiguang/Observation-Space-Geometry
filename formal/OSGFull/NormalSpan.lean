import OSGFull.NormalGradient
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def sample (K : X × Y → ℝ) (p : Fin r → X) (q : Fin r → Y) (b : X × Y) :
    Coord r →L[ℝ] Coord r :=
  (read p).comp ((fderiv ℝ (gradX K) b).comp ((ContinuousLinearMap.inr ℝ X Y).comp
    (combination q)))

theorem annihilate [FiniteDimensional ℝ X] (hk : ContDiffAt ℝ ∞ K a) (p : Fin r → X) (q : Fin r → Y)
    (hr : order K a = r) (hs : Function.Surjective (sample K p q a))
    (v : Y) (hv : read p (fderiv ℝ (gradX K) a (0,v)) = 0) :
    fderiv ℝ (gradX K) a (0,v) = 0 := by
  let M := (mixed K a).toLinearMap
  let B := M.rangeRestrict.comp (combination p).toLinearMap
  have hB : Function.Injective B := by
    intro u w he
    have hh : mixed K a (combination p u) = mixed K a (combination p w) :=
      congrArg Subtype.val he
    funext i
    obtain ⟨d,hd⟩ := hs (Pi.single i 1)
    have hd' (j : Fin r) : mixed K a (p j) (combination q d) = (Pi.single i 1 : Coord r) j := by
      rw [← grad_right hk]
      exact congrFun hd j
    have he' := DFunLike.congr_fun hh (combination q d)
    simpa [combination_apply p,ContinuousLinearMap.sum_apply,hd',Pi.single_apply] using he'
  have hdim : finrank ℝ (Coord r) = finrank ℝ (LinearMap.range M) := by
    rw [finrank_pi,Fintype.card_fin]
    exact hr.symm
  have hS := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := B)).mp hB
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨u,hu⟩ := hS (M.rangeRestrict x)
  have hu' : mixed K a (combination p u) = mixed K a x := congrArg Subtype.val hu
  have hzero (j : Fin r) : mixed K a (p j) v = 0 := by
    rw [← grad_right hk]
    exact congrFun hv j
  rw [grad_right hk,← hu']
  simp [combination_apply,ContinuousLinearMap.sum_apply,hzero]

end OSG.Normal
