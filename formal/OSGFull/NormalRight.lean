import OSGFull.NormalChange
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def remainder (K : X × Y → ℝ) (U : X × Coord r → ℝ) (z : X × Y → Coord r) (b : X × Y) :=
  K b - U (b.1,z b)

def target (z : X × Y → Coord r) (b : X × Y) := (z b,b.2)

variable {U : X × Coord r → ℝ} {z w : X × Y → Coord r}

theorem target_diff (hz : DifferentiableAt ℝ z a) (d : X × Y) :
    fderiv ℝ (target z) a d = (fderiv ℝ z a d,d.2) :=
  DFunLike.congr_fun (hz.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt).fderiv d

theorem remainder_diff (hk : DifferentiableAt ℝ K a)
    (hu : DifferentiableAt ℝ U (a.1,z a)) (hz : DifferentiableAt ℝ z a) (d : X × Y) :
    fderiv ℝ (remainder K U z) a d =
      fderiv ℝ K a d - fderiv ℝ U (a.1,z a) (d.1,fderiv ℝ z a d) :=
  DFunLike.congr_fun (hk.hasFDerivAt.sub (hu.hasFDerivAt.comp a
    ((ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk hz.hasFDerivAt))).fderiv d

theorem right [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (p : Fin r → X)
    (hk : Smooth K a) (hu : Smooth U (a.1,0)) (hz : Smooth z a) (h0 : z a = 0)
    (hd : ∀ t, fderiv ℝ z a (combination p t,0) = -t)
    (he : ∀ᶠ b in 𝓝 a, ∀ u, fderiv ℝ U (b.1,z b) (u,0) = fderiv ℝ K b (u,0)) :
    ∃ V : Coord r × Y → ℝ, Smooth V (0,a.2) ∧
      ∀ᶠ b in 𝓝 a, K b = U (b.1,z b) + V (z b,b.2) := by
  let L := (combination p).prodMap (ContinuousLinearMap.id ℝ Y)
  have hf : Smooth (target z) a := hz.mono fun _ h => h.prodMk contDiffAt_snd
  have hi : Function.Injective ((fderiv ℝ (target z) a).comp L) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,y⟩ hy
    change fderiv ℝ (target z) a (combination p t,y) = 0 at hy
    rw [target_diff (hz.atPoint.differentiableAt (by simp))] at hy
    have h : y = 0 := congrArg Prod.snd hy
    subst y
    rw [hd] at hy
    have ht : -t = 0 := congrArg Prod.fst hy
    exact Prod.ext (neg_eq_zero.mp ht) rfl
  have ht : Tendsto (fun b : X × Y => (b.1,z b)) (𝓝 a) (𝓝 (a.1,0)) := by
    rw [← h0]
    exact continuousAt_fst.prodMk_nhds hz.atPoint.continuousAt
  have hh : Smooth (remainder K U z) a := by
    filter_upwards [hk,hz,ht.eventually hu] with b hbk hbz hbu
    exact hbk.sub (hbu.comp b (f := fun x : X × Y => (x.1,z x)) (contDiffAt_fst.prodMk hbz))
  have hker : ∀ᶠ b in 𝓝 a, ∀ d, fderiv ℝ (target z) b d = 0 →
      fderiv ℝ (remainder K U z) b d = 0 := by
    filter_upwards [hk,hz,ht.eventually hu,he] with b hbk hbz hbu hbe
    have D := hbz.differentiableAt (by simp)
    rintro ⟨x,y⟩ h
    rw [target_diff D] at h
    have h' : y = 0 := congrArg Prod.snd h
    subst y
    have ht' : fderiv ℝ z b (x,0) = 0 := congrArg Prod.fst h
    rw [remainder_diff (hbk.differentiableAt (by simp))
      (hbu.differentiableAt (by simp)) D,ht',hbe,sub_self]
  obtain ⟨g,hg,hs,_,he'⟩ := fiber hf hh L hi hker
  let G := fun c => a + L (g c)
  refine ⟨remainder K U z ∘ G,?_,he'.mono fun _ h => (sub_eq_iff_eq_add'.mp h)⟩
  have hG : Smooth G (target z a) := hs.mono fun _ h =>
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ h)
  have H : Smooth (remainder K U z) (G (target z a)) := by simpa [G,hg] using hh
  have H' := H.comp hG
  rwa [show target z a = (0,a.2) by simp [target,h0]] at H'

end OSG.Normal
