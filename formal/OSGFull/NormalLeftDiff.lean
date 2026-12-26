import OSGFull.NormalLeft
open Filter Module Set OSG.MixedBound
open scoped Topology ContDiff
noncomputable section
namespace OSG.Normal
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : ℕ} {K : X × Y → ℝ} {a : X × Y}

theorem pair_sym (v w : Coord r) : Leg.pair v w = Leg.pair w v :=
  dotProduct_comm v w

set_option maxHeartbeats 500000 in
theorem left_diff (q : Fin r → Y)
    {W : X × Coord r → Coord r} {b : X × Coord r}
    (hk : DifferentiableAt ℝ K (b.1,a.2 + combination q (W b)))
    (hk0 : DifferentiableAt ℝ K (a.1,a.2 + combination q (W b)))
    (hw : DifferentiableAt ℝ W b) (he : shear K a q (b.1,W b) = b)
    (u : X) (v : Coord r) :
    fderiv ℝ (left K a q W) b (u,v) =
      gradX K (b.1,a.2 + combination q (W b)) u + Leg.pair (W b) v := by
  have hx := (ContinuousLinearMap.fst ℝ X (Coord r)).hasFDerivAt (x := b)
  have hz := (ContinuousLinearMap.snd ℝ X (Coord r)).hasFDerivAt (x := b)
  have hy := ((combination q).hasFDerivAt.comp b hw.hasFDerivAt).const_add a.2
  have h1 := hk.hasFDerivAt.comp b (hx.prodMk hy)
  have h2 := hk0.hasFDerivAt.comp b ((hasFDerivAt_const a.1 b (𝕜 := ℝ)).prodMk hy)
  have h3 := (((Leg.pair (n := Fin r)).hasFDerivAt.comp b hw.hasFDerivAt).clm_apply
    hw.hasFDerivAt).const_mul (1/2 : ℝ)
  have h4 := ((Leg.pair (n := Fin r)).hasFDerivAt.comp b hz).clm_apply hw.hasFDerivAt
  have hd := ((h1.sub h2).sub h3).add h4
  refine (DFunLike.congr_fun hd.fderiv (u,v)).trans ?_
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,smul_eq_mul,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply]
  let d := fderiv ℝ W b (u,v)
  have hh : W b + response K a q (a.1,W b) - response K a q (b.1,W b) = b.2 :=
    congrArg Prod.snd he
  have he' := congrArg (fun t => Leg.pair t d) hh
  simp only [map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply] at he'
  change fderiv ℝ K (b.1,a.2 + combination q (W b)) (u,combination q d) -
    fderiv ℝ K (a.1,a.2 + combination q (W b)) (0,combination q d) -
    1 / 2 * (Leg.pair (W b) d + Leg.pair d (W b)) + (Leg.pair b.2 d + Leg.pair v (W b)) = _
  rw [show (u,combination q d) = (u,0) + (0,combination q d) by simp,map_add,
    row_pair K a q,row_pair K a q,pair_sym d (W b),pair_sym v (W b)]
  change _ = fderiv ℝ K (b.1,a.2 + combination q (W b)) (u,0) + _
  rw [← he']
  ring

end OSG.Normal
