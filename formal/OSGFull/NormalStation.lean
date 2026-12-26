import OSGFull.NormalRight
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

variable {U : X × Coord r → ℝ} {V : Coord r × Y → ℝ} {z w : X × Y → Coord r}

theorem station (p : Fin r → X)
    (hk : Smooth K a) (hu : Smooth U (a.1,0)) (hv : Smooth V (0,a.2))
    (hz : Smooth z a) (h0 : z a = 0)
    (hd : ∀ t, fderiv ℝ z a (combination p t,0) = -t)
    (he : ∀ᶠ b in 𝓝 a, ∀ u, fderiv ℝ U (b.1,z b) (u,0) = fderiv ℝ K b (u,0))
    (hi : ∀ᶠ b in 𝓝 a, K b = U (b.1,z b) + V (z b,b.2)) :
    ∀ᶠ b in 𝓝 a, ∀ t,
      fderiv ℝ U (b.1,z b) (0,t) + fderiv ℝ V (z b,b.2) (t,0) = 0 := by
  let L : Coord r →L[ℝ] X × Y := (-combination p).prod 0
  let D := fun b => (fderiv ℝ z b).comp L
  have hc : ContinuousAt D a := by
    let T : ((X × Y →L[ℝ] Coord r) →L[ℝ] (Coord r →L[ℝ] Coord r)) := L.precomp (Coord r)
    exact T.continuous.continuousAt.comp hz.grad.atPoint.continuousAt
  have hl (t : Coord r) : D a t = t := by
    change fderiv ℝ z a (-combination p t,0) = _
    rw [show (-combination p t,(0 : Y)) = -(combination p t,(0 : Y)) by simp,map_neg,hd,neg_neg]
  have ht : Tendsto z (𝓝 a) (𝓝 0) := h0 ▸ hz.atPoint.continuousAt.tendsto
  have h1 : Tendsto (fun b : X × Y => (b.1,z b)) (𝓝 a) (𝓝 (a.1,0)) :=
    continuousAt_fst.prodMk_nhds ht
  have h2 : Tendsto (target z) (𝓝 a) (𝓝 (0,a.2)) := ht.prodMk_nhds continuousAt_snd
  filter_upwards [hk,hz,h1.eventually hu,h2.eventually hv,hi.eventually_nhds,
    he,stable hc hl] with b bk bz bu bv bi be bs
  intro t
  obtain ⟨d,hd'⟩ := bs t
  let u := -combination p d
  have dh : fderiv ℝ z b (u,0) = t := hd'
  have h := ((bv.differentiableAt (by simp)).hasFDerivAt.comp b
    ((bz.differentiableAt (by simp)).hasFDerivAt.prodMk
      (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt))
  have hh : remainder K U z =ᶠ[𝓝 b] V ∘ target z :=
    bi.mono fun _ hx => sub_eq_iff_eq_add'.mpr hx
  have hder := DFunLike.congr_fun (h.congr_of_eventuallyEq hh).fderiv (u,0)
  change fderiv ℝ (remainder K U z) b (u,0) =
    fderiv ℝ V (z b,b.2) (fderiv ℝ z b (u,0),0) at hder
  rw [remainder_diff (bk.differentiableAt (by simp)) (bu.differentiableAt (by simp))
    (bz.differentiableAt (by simp)),dh,
    show (u,t) = (u,(0 : Coord r)) + (0,t) by simp,map_add,be] at hder
  rw [← hder]
  abel

end OSG.Normal
