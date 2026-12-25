import Profile.Core
import Mathlib.Topology.MetricSpace.Contracting

/-! Banach's theorem applied on the invariant closed ball, and the separate global test. -/
noncomputable section
namespace Profile
open scoped NNReal

theorem fixed_profile {U : Type*} [MetricSpace U] [CompleteSpace U] (T : U → U)
    (c : U) {K : ℝ≥0} {a r : ℝ} (hr : 0 ≤ r)
    (hk : K < 1) (h0 : dist (T c) c ≤ a) (hin : a + K*r < r)
    (h : ∀ x y, dist x c ≤ r → dist y c ≤ r → dist (T x) (T y) ≤ K * dist x y) :
    ∃! x, dist x c ≤ r ∧ T x = x := by
  let S := Metric.closedBall c r
  have hc : c ∈ S := Metric.mem_closedBall.mpr (by simpa using hr)
  letI : Nonempty S := ⟨⟨c,hc⟩⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have keep : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    apply Metric.mem_closedBall.mpr
    calc
      _ ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ K*r+a := add_le_add ((h x c hx' (by simpa using hr)).trans
        (mul_le_mul_of_nonneg_left hx' K.coe_nonneg)) h0
      _ ≤ r := by linarith
  let F : S → S := fun x => ⟨T x,keep x x.property⟩
  have hf : ContractingWith K F := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact h x y (Metric.mem_closedBall.mp x.property) (Metric.mem_closedBall.mp y.property)
  let p := ContractingWith.fixedPoint F hf
  refine ⟨p,⟨Metric.mem_closedBall.mp p.property,?_⟩,?_⟩
  · exact congrArg Subtype.val (show F p = p from hf.fixedPoint_isFixedPt)
  rintro x ⟨hx,ht⟩
  let z : S := ⟨x,Metric.mem_closedBall.mpr hx⟩
  have hz : Function.IsFixedPt F z := Subtype.ext ht
  exact congrArg Subtype.val (hf.fixedPoint_unique hz)

theorem global_profile {U : Type*} (g : U → ℝ) (T : U → U)
    (ball feasible : U → Prop) (c x u : U)
    (hc : ball c) (hsub : ∀ v, ball v → feasible v)
    (hmin : ∀ v, ball v → g u ≤ g v) (hu : ball u)
    (hguard : ∀ v, feasible v → g v ≤ g c → ball v)
    (hcrit : ∀ v, ball v → g v ≤ g c → (∀ w, ball w → g v ≤ g w) → T v = v)
    (hfix : ∀ v, ball v → T v = v → v = x) :
    feasible x ∧ (∀ v, feasible v → g x ≤ g v) ∧
       (∀ v, feasible v → g v ≤ g x → v = x) := by
  have huc := hmin c hc
  have eq := hfix u hu (hcrit u hu huc hmin)
  subst x
  refine ⟨hsub u hu,?_,?_⟩
  · intro v hv
    by_cases hh : g v ≤ g c
    · exact hmin v (hguard v hv hh)
    exact huc.trans (le_of_not_ge hh)
  intro v hv hl
  have hc' := hl.trans huc
  have hb := hguard v hv hc'
  exact hfix v hb (hcrit v hb hc' (fun w hw => hl.trans (hmin w hw)))

end Profile
