import OSGFull.TransportPrimitive
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
open MeasureTheory Filter Set Metric Function
open scoped NNReal Interval Topology
namespace OSG.Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b c : ℝ}

theorem contracting (A : C(Segment a b,E →L[ℝ] E)) (x : E) (hc : ∀ t, ‖A t‖ ≤ c) :
    ContractingWith (1/2 : ℝ≥0) (iteration A x c) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist ((weight a b c t)⁻¹ • primitive A x c u t)
    ((weight a b c t)⁻¹ • primitive A x c v t) ≤ _
  have hw := weight_pos a b c t
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)]
  rw [inv_mul_le_iff₀ hw,primitive,primitive,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub ((vel_cont A c u).intervalIntegrable _ _)
      ((vel_cont A c v).intervalIntegrable _ _)]
  refine (integral_bound (a := a) (b := b) (c := c) t.property dist_nonneg
    _ (vel_lip A c hc u v)).trans ?_
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact le_of_eq (by ring)

theorem linear_ode (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (uIcc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ uIcc a b, HasDerivAt u (A t (u t)) t := by
  let B : C(Segment a b,E →L[ℝ] E) := ⟨_,continuousOn_iff_continuous_restrict.mp hA⟩
  obtain ⟨c,hc⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA
  have h := contracting B x (c := c) (fun t => hc _ t.property)
  let v := ContractingWith.fixedPoint _ h
  have he : iteration B x c v = v := ContractingWith.fixedPoint_isFixedPt h
  refine ⟨primitive B x c v,by simp [primitive],?_⟩
  intro t ht
  have eq : (weight a b c t)⁻¹ • primitive B x c v t = v ⟨t,ht⟩ :=
    DFunLike.congr_fun he (⟨t,ht⟩ : Segment a b)
  have hc' : clamp a b t = ⟨t,ht⟩ := projIcc_of_mem _ ht
  have hd := primitive_deriv B x c v t
  rw [velocity,hc',← eq,map_smul,smul_inv_smul₀ (weight_pos a b c t).ne'] at hd
  exact hd

end OSG.Transport
