import OSGFull.NormalGradient
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def push (a : X × Y) (q : Fin r → Y) (b : X × Coord r) :=
  (b.1,a.2 + combination q b.2)

def response (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y) (b : X × Coord r) :=
  read (fun i => ((0 : X),q i)) (fderiv ℝ K (push a q b))

def shear (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y) (b : X × Coord r) :=
  (b.1,b.2 + response K a q (a.1,b.2) - response K a q b)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem push_zero (a : X × Y) (q : Fin r → Y) : push a q (a.1,0) = a := by
  simp [push]

theorem shear_zero (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y) :
    shear K a q (a.1,0) = (a.1,0) := by simp [shear]

theorem push_diff (a : X × Y) (q : Fin r → Y) (b : X × Coord r) :
    HasFDerivAt (push a q) ((ContinuousLinearMap.id ℝ X).prodMap (combination q)) b := by
  have h := (ContinuousLinearMap.fst ℝ X (Coord r)).hasFDerivAt.prodMk
    (((combination q).hasFDerivAt.comp b (ContinuousLinearMap.snd ℝ X (Coord r)).hasFDerivAt).const_add a.2)
  exact h

theorem shear_smooth (hk : Smooth K a) (q : Fin r → Y) :
    Smooth (shear K a q) (a.1,0) := by
  have hp : Smooth (push a q) (a.1,0) := by
    apply Eventually.of_forall
    intro x
    exact contDiffAt_fst.prodMk
      (contDiffAt_const.add ((combination q).contDiff.contDiffAt.comp x contDiffAt_snd))
  have hg := hk.grad
  rw [← push_zero a q] at hg
  have hR : Smooth (response K a q) (a.1,0) :=
    (hg.comp hp).mono fun _ h => (read (fun i => ((0 : X),q i))).contDiff.contDiffAt.comp _ h
  have hc : Smooth (fun b : X × Coord r => (a.1,b.2)) (a.1,0) :=
    Eventually.of_forall fun _ => contDiffAt_const.prodMk contDiffAt_snd
  have hc' := Smooth.comp (f := fun b : X × Coord r => (a.1,b.2)) hR hc
  filter_upwards [hR,hc'] with b h1 h2
  exact contDiffAt_fst.prodMk ((contDiffAt_snd.add h2).sub h1)

theorem shear_diff (hk : Smooth K a) (q : Fin r → Y) (u : X) (v : Coord r) :
    fderiv ℝ (shear K a q) (a.1,0) (u,v) = (u,v - fun i => mixed K a u (q i)) := by
  let b : X × Coord r := (a.1,0)
  let R := read (fun i => ((0 : X),q i))
  have hd : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) a) (push a q b) := by
    rw [show push a q b = a from push_zero a q]
    exact (hk.grad.atPoint.differentiableAt (by simp)).hasFDerivAt
  have hR := R.hasFDerivAt.comp b (hd.comp b (push_diff a q b))
  have hf := (ContinuousLinearMap.fst ℝ X (Coord r)).hasFDerivAt (x := b)
  have hs := (ContinuousLinearMap.snd ℝ X (Coord r)).hasFDerivAt (x := b)
  have ht := (hasFDerivAt_const a.1 b (𝕜 := ℝ)).prodMk hs
  have h := hf.prodMk ((hs.add (hR.comp b ht)).sub hR)
  refine (DFunLike.congr_fun h.fderiv (u,v)).trans (Prod.ext rfl ?_)
  let D := fderiv ℝ (fderiv ℝ K) a
  change v + R (D (0,combination q v)) - R (D (u,combination q v)) = v - R (D (u,0))
  rw [show (u,combination q v) = (u,0) + (0,combination q v) by simp,map_add,map_add]
  abel

end OSG.Normal
