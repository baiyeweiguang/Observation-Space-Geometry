import OSGFull.NormalChange
import OSGFull.LegMin
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

def left (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y) (W : X × Coord r → Coord r)
    (b : X × Coord r) :=
  K (b.1,a.2 + combination q (W b)) - K (a.1,a.2 + combination q (W b)) -
    (1/2 : ℝ) * Leg.pair (W b) (W b) + Leg.pair b.2 (W b)

variable {W : X × Coord r → Coord r}

set_option maxHeartbeats 550000 in
theorem left_smooth (hk : Smooth K a) (q : Fin r → Y)
    (hw : Smooth W (a.1,0)) (h0 : W (a.1,0) = 0) : Smooth (left K a q W) (a.1,0) := by
  let y := fun b => a.2 + combination q (W b)
  have hy : Smooth y (a.1,0) :=
    hw.mono fun _ h => contDiffAt_const.add ((combination q).contDiff.contDiffAt.comp _ h)
  have he : y (a.1,0) = a.2 := by simp [y,h0]
  have h1 : Smooth (fun b : X × Coord r => (b.1,y b)) (a.1,0) :=
    hy.mono fun _ h => contDiffAt_fst.prodMk h
  have h2 : Smooth (fun b : X × Coord r => (a.1,y b)) (a.1,0) :=
    hy.mono fun _ h => contDiffAt_const.prodMk h
  have hh : Smooth K (a.1,y (a.1,0)) := by rw [he]; exact hk
  filter_upwards [hh.comp (f := fun b : X × Coord r => (b.1,y b)) h1,
    hh.comp (f := fun b : X × Coord r => (a.1,y b)) h2,hw] with b h1' h2' hb
  have hd : ContDiffAt ℝ ∞ (fun b : X × Coord r => Leg.pair (W b) (W b)) b :=
    ((Leg.pair (n := Fin r)).contDiff.contDiffAt.comp _ hb).clm_apply hb
  have ht : ContDiffAt ℝ ∞ (fun b : X × Coord r => Leg.pair b.2 (W b)) b :=
    ((Leg.pair (n := Fin r)).contDiff.contDiffAt.comp _ contDiffAt_snd).clm_apply hb
  exact ((h1'.sub h2').sub ((contDiffAt_const (c := (1/2:ℝ))).mul hd)).add ht

theorem row_pair (K : X × Y → ℝ) (a : X × Y) (q : Fin r → Y)
    (x : X) (u v : Coord r) :
    fderiv ℝ K (x,a.2 + combination q u) (0,combination q v) =
      Leg.pair (response K a q (x,u)) v := by
  let A := fderiv ℝ K (x,a.2 + combination q u)
  have he : ((0:X),combination q v) = ∑ i, v i • ((0:X),q i) := by
    change (ContinuousLinearMap.inr ℝ X Y) (combination q v) = _
    rw [combination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (ContinuousLinearMap.inr ℝ X Y) _ _
  rw [he,map_sum]
  change _ = ∑ i, A (0,q i) * v i
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

end OSG.Normal
