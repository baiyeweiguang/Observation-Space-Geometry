import OSGFull.NormalPartial
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem implicit_stationary (F : X → Y → ℝ) {x : X} {y : Y}
    (hf : Smooth (Function.uncurry F) (x,y))
    (hs : fderiv ℝ (F x) y = 0)
    (hp : ∀ v : Y, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (F x)) y v v) :
    ∃ z : X → Y, z x = y ∧ Smooth z x ∧
      (∀ᶠ b in 𝓝 x, fderiv ℝ (F b) (z b) = 0) ∧
      ∀ᶠ b : X × Y in 𝓝 (x,y), fderiv ℝ (F b.1) b.2 = 0 → b.2 = z b.1 := by
  let G := implicitMap (Function.uncurry F)
  have ht {b : X × Y} (h : ContDiffAt ℝ ∞ (Function.uncurry F) b) :
      G b = (b.1,pairDual Y (fderiv ℝ (F b.1) b.2)) := by
    rw [show G b = (b.1,pairDual Y (partialY (Function.uncurry F) b)) from rfl,
      partial_eq h]
    rfl
  have h0 : G (x,y) = (x,0) := by rw [ht hf.atPoint]; simp [hs]
  obtain ⟨g,hg,hg',hl,hr⟩ := inverse (implicit_smooth hf) (implicit_regular hf hp)
  change g (G (x,y)) = (x,y) at hg
  change Smooth g (G (x,y)) at hg'
  change ∀ᶠ c in 𝓝 (G (x,y)), G (g c) = c at hr
  rw [h0] at hg hg' hr
  let e := fun u : X => (u,(0:Y))
  have he : Smooth e x := Eventually.of_forall fun _ => contDiffAt_id.prodMk contDiffAt_const
  have he' := hg'.comp (f := e) he
  have hge : (g ∘ e) x = (x,y) := hg
  have hT := he'.atPoint.continuousAt.tendsto
  rw [hge] at hT
  refine ⟨Prod.snd ∘ g ∘ e,congrArg Prod.snd hg,
    he'.mono (fun _ h => contDiffAt_snd.comp _ h),?_,?_⟩
  · filter_upwards [hT.eventually hf,he.atPoint.continuousAt.eventually hr] with b hb hr'
    rw [ht (b := g (e b)) hb] at hr'
    have hx : (g (e b)).1 = b := congrArg Prod.fst hr'
    have hh : pairDual Y (fderiv ℝ (F ((g (e b)).1)) (g (e b)).2) = 0 := congrArg Prod.snd hr'
    rw [hx,map_eq_zero_iff _ (pairDual Y).injective] at hh
    exact hh
  · filter_upwards [hf,hl] with b hb hl'
    intro h
    change g (G b) = b at hl'
    rw [ht hb,h,map_zero] at hl'
    exact congrArg Prod.snd hl'.symm

end OSG.Normal
