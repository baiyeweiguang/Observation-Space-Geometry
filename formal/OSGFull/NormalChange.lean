import OSGFull.NormalShear
import OSGFull.NormalCompressed
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem shear_inverse [FiniteDimensional ℝ X] (hk : Smooth K a) (q : Fin r → Y) :
    ∃ W : X × Coord r → Coord r, W (a.1,0) = 0 ∧ Smooth W (a.1,0) ∧
      (∀ᶠ b in 𝓝 (a.1,(0 : Coord r)), W (shear K a q b) = b.2) ∧
      (∀ᶠ b : X × Coord r in 𝓝 (a.1,0), shear K a q (b.1,W b) = b) := by
  have hi : Function.Injective (fderiv ℝ (shear K a q) (a.1,0)) := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    rw [shear_diff hk,shear_diff hk] at he
    have hu : u = u' := congrArg Prod.fst he
    subst u'
    exact Prod.ext rfl (sub_left_inj.mp (congrArg Prod.snd he))
  obtain ⟨g,hg,hs,hl,hr⟩ := inverse (shear_smooth hk q) hi
  rw [shear_zero] at hg hs hr
  refine ⟨Prod.snd ∘ g,congrArg Prod.snd hg,hs.mono fun _ h => contDiffAt_snd.comp _ h,
    hl.mono fun _ h => congrArg Prod.snd h,?_⟩
  filter_upwards [hr] with b hb
  have hx := congrArg Prod.fst hb
  change (g b).1 = b.1 at hx
  exact (congrArg (shear K a q) (show (b.1,(Prod.snd ∘ g) b) = g b from
    Prod.ext hx.symm rfl)).trans hb

def label (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y)
    (w : X × Y → Coord r) (b : X × Y) := (shear K a q (b.1,w b)).2

theorem label_diff (hk : Smooth K a) (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    {w : X × Y → Coord r} (hw : Smooth w a) (hw0 : w a = 0)
    (he : ∀ᶠ b in 𝓝 a, gradX K b = gradX K (b.1,a.2 + combination q (w b)))
    (t : Coord r) : fderiv ℝ (label K a q w) a (combination p t,0) = -t := by
  have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk
    (hw.atPoint.differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt (shear K a q) (fderiv ℝ (shear K a q) (a.1,0)) (a.1,w a) := by
    rw [hw0]
    exact ((shear_smooth hk q).atPoint.differentiableAt (by simp)).hasFDerivAt
  refine (DFunLike.congr_fun (hg.comp a h).snd.fderiv (combination p t,0)).trans ?_
  change (fderiv ℝ (shear K a q) (a.1,0) (combination p t,fderiv ℝ w a (combination p t,0))).2 = _
  rw [shear_diff hk,compressed_diff hk p q hp hw hw0 he]
  simp [on_frame p q hp]

end OSG.Normal
