import OSGFull.NormalSpan
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def record (K : X × Y → ℝ) (p : Fin r → X) (b : X × Y) :=
  (b.1, read p (gradX K b))

theorem record_diff (hk : Smooth K a) (p : Fin r → X) (d : X × Y) :
    fderiv ℝ (record K p) a d = (d.1,read p (fderiv ℝ (gradX K) a d)) := by
  have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk
    ((read p).hasFDerivAt.comp a ((grad_smooth hk).atPoint.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv d

theorem slice [FiniteDimensional ℝ X] (hk : Smooth K a) (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    (hr : ∀ᶠ b in 𝓝 a, order K b = r) :
    ∀ᶠ b in 𝓝 a, ∀ d, fderiv ℝ (record K p) b d = 0 → fderiv ℝ (gradX K) b d = 0 := by
  have hc : ContinuousAt (sample K p q) a := by
    have hd := (grad_smooth hk).grad.atPoint.continuousAt
    unfold sample
    let B := (ContinuousLinearMap.inr ℝ X Y).comp (combination q)
    let T : ((X × Y →L[ℝ] (X →L[ℝ] ℝ)) →L[ℝ] (Coord r →L[ℝ] (X →L[ℝ] ℝ))) := B.precomp (X →L[ℝ] ℝ)
    let R := ContinuousLinearMap.compL ℝ (Coord r) (X →L[ℝ] ℝ) (Coord r) (read p)
    exact R.continuous.continuousAt.comp (T.continuous.continuousAt.comp hd)
  have hu := stable hc (along_frame hk.atPoint p q hp)
  filter_upwards [hu,hr,hk.eventually_nhds] with b hb hbr hbk
  rintro ⟨x,y⟩ he
  rw [record_diff hbk] at he
  have hx : x = 0 := congrArg Prod.fst he
  subst x
  exact annihilate hbk.self_of_nhds p q hbr hb y (congrArg Prod.snd he)

theorem compression [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (hk : Smooth K a) (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    (hr : ∀ᶠ b in 𝓝 a, order K b = r) :
    ∃ w : X × Y → Coord r, w a = 0 ∧ Smooth w a ∧
      ∀ᶠ b in 𝓝 a, gradX K b = gradX K (b.1,a.2 + combination q (w b)) := by
  let L := (ContinuousLinearMap.id ℝ X).prodMap (combination q)
  have hF : Smooth (record K p) a := (grad_smooth hk).mono fun _ h =>
    contDiffAt_fst.prodMk ((read p).contDiff.contDiffAt.comp _ h)
  have hi : Function.Injective ((fderiv ℝ (record K p) a).comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    change fderiv ℝ (record K p) a (x,combination q y) = 0 at he
    rw [record_diff hk] at he
    have hx : x = 0 := congrArg Prod.fst he
    subst x
    rw [along_frame hk.atPoint p q hp] at he
    exact Prod.ext rfl (congrArg Prod.snd he)
  obtain ⟨g,h0,hg,hs,he⟩ := fiber hF (grad_smooth hk) L hi (slice hk p q hp hr)
  refine ⟨fun b => (g (record K p b)).2,congrArg Prod.snd h0,
    (hg.comp hF).mono (fun _ h => contDiffAt_snd.comp _ h),?_⟩
  filter_upwards [he,hF.atPoint.continuousAt.eventually hs] with b hb hb2
  have hfst : b.1 = (a + L (g (record K p b))).1 := (congrArg Prod.fst hb2).symm
  exact hb.trans (congrArg (gradX K) (Prod.ext hfst.symm rfl))

end OSG.Normal
