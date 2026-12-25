import ObsGeom.QuadraticAtlas
import Mathlib.Tactic.Linarith
/-! A strict threshold is a system of real equalities. This file checks
the soundness of a certificate; completeness uses the real Nullstellensatz
in the accompanying proof. -/
noncomputable section
namespace ObsGeom
open Finset

theorem threshold_weak (q a : ℝ) : q ≤ a ↔ ∃ t : ℝ, q+t^2=a := by
  constructor
  · intro h; exact ⟨√(a-q),by rw [Real.sq_sqrt (sub_nonneg.mpr h)]; ring⟩
  · rintro ⟨t,ht⟩; nlinarith [sq_nonneg t]

theorem threshold_strict (q a : ℝ) : q < a ↔ ∃ t v : ℝ, q+t^2=a ∧ t*v=1 := by
  rw [← sub_pos,← square_unit]
  constructor
  · rintro ⟨t,v,h,e⟩; exact ⟨t,v,by linarith,e⟩
  · rintro ⟨t,v,h,e⟩; exact ⟨t,v,by linarith,e⟩

theorem exact_threshold {E I J : Type*} (c : E → I) (p : E → J)
    (L K : E → E → Prop) (hc : spansFibre c L) (hp : spansFibre p K)
    (f : (E → ℝ) → (E → ℝ) → ℝ) (a : ℝ) :
    (∀ u v, calibratedImage c p u v → a ≤ f u v) ↔
    ¬ ∃ u v t r, quadAtlas (fun _ => True) L K u v ∧ f u v + t^2 = a ∧ t*r = 1 := by
  constructor
  · rintro h ⟨u,v,t,r,hq,e,w⟩
    exact (not_lt_of_ge (h u v ((quadratic_pinhole c p L K hc hp u v).mp hq)))
      ((threshold_strict _ _).mpr ⟨t,r,e,w⟩)
  · intro h u v hv
    by_contra! hn
    obtain ⟨t,r,e,w⟩ := (threshold_strict _ _).mp hn
    exact h ⟨u,v,t,r,(quadratic_pinhole c p L K hc hp u v).mpr hv,e,w⟩

theorem sos_refutes {X I J : Type*} [Fintype I] [Fintype J]
    (q b : I → X → ℝ) (h : J → X → ℝ)
    (cert : ∀ x, -1 = (∑ j, (h j x)^2) + ∑ i, b i x * q i x) :
    ¬∃ x, ∀ i, q i x = 0 := by
  rintro ⟨x,hx⟩
  have e := cert x
  simp only [hx,mul_zero,sum_const_zero,add_zero] at e
  have nn : 0 ≤ ∑ j, (h j x)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem ray_chain_separated (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a+b=c+d) : 1/(a^2+b^2+c^2+d^2)*(c+d)^2 > 1/2 := by
  have den : 0 < a^2+b^2+c^2+d^2 := by positivity
  rw [one_div,inv_mul_eq_div,gt_iff_lt,lt_div_iff₀ den]
  nlinarith [congrArg (fun z : ℝ => z^2) h, mul_pos ha hb, mul_pos hc hd]

/-- Sign-corrected horizontal residuals on a rectangular four-cycle,
listed in positive, positive, negative, negative order. -/
theorem four_cycle_bound (a b c d x y u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hz : a+b=c+d) (h : a*x+b*y+c*u+d*v=c+d) :
    1/2 < x^2+y^2+u^2+v^2 := by
  have hh : (a*x+b*y+c*u+d*v)^2 ≤ (a^2+b^2+c^2+d^2)*(x^2+y^2+u^2+v^2) := by
    linarith only [sq_nonneg (a*y-b*x),sq_nonneg (a*u-c*x),sq_nonneg (a*v-d*x),
      sq_nonneg (b*u-c*y),sq_nonneg (b*v-d*y),sq_nonneg (c*v-d*u)]
  have he := ray_chain_separated _ _ _ _ ha hb hc hd hz
  rw [one_div,inv_mul_eq_div] at he
  rw [h,mul_comm] at hh
  exact he.trans_le ((div_le_iff₀ (by positivity)).mpr hh)

theorem four_cycle_approach (t : ℝ) (ht : 0 < t) (small : t < 1) :
    1*((1+t)/2) + t*0 + 1*((1+t)/2) + t*0 = 1+t ∧
    ((1+t)/2)^2+(0:ℝ)^2+((1+t)/2)^2+(0:ℝ)^2 < 1/2+2*t := by
  constructor
  · ring
  · nlinarith
end ObsGeom
