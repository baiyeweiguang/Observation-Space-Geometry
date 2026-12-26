import OSGFull.NormalSlice
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem compressed_diff (hk : Smooth K a) (p : Fin r → X) (q : Fin r → Y)
    (hp : ∀ i j, mixed K a (p i) (q j) = if i = j then 1 else 0)
    {w : X × Y → Coord r} (hw : Smooth w a) (hw0 : w a = 0)
    (he : ∀ᶠ b in 𝓝 a, gradX K b = gradX K (b.1,a.2 + combination q (w b)))
    (u : X) : fderiv ℝ w a (u,0) = 0 := by
  let D := fderiv ℝ (gradX K) a
  let F := fun b : X × Y => (b.1,a.2 + combination q (w b))
  have ha : F a = a := by simp [F,hw0]
  have hd : HasFDerivAt (gradX K) D a :=
    ((grad_smooth hk).atPoint.differentiableAt (by simp)).hasFDerivAt
  have h := (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.prodMk
    (((combination q).hasFDerivAt.comp a
      (hw.atPoint.differentiableAt (by simp)).hasFDerivAt).const_add a.2)
  have hd' : HasFDerivAt (gradX K) D (F a) := ha.symm ▸ hd
  have hi : ∀ᶠ b in 𝓝 a, (gradX K ∘ F) b = gradX K b := he.mono fun _ hb => hb.symm
  have hh := DFunLike.congr_fun (((hd'.comp a h).congr_of_eventuallyEq (Filter.EventuallyEq.symm hi)).unique hd) (u,0)
  let v := fderiv ℝ w a (u,0)
  change D (u,combination q v) = D (u,0) at hh
  rw [show (u,combination q v) = (u,0) + (0,combination q v) by simp,map_add] at hh
  have hz : D (0,combination q v) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  change v = 0
  rw [← along_frame hk.atPoint p q hp v]
  exact (congrArg (read p) hz).trans (map_zero _)

end OSG.Normal
