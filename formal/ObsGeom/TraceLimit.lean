import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! Finite positive trace sums at increasing orders. The admissible finite sets
can grow at any speed, provided that they eventually contain every test point.
The infimum need not be attained. -/
noncomputable section
namespace ObsGeom
open Filter Finset Real
open scoped Topology
variable {X : Type*}

def heatSum (w f : X → ℝ) (s : Finset X) (t : ℝ) :=
  ∑ x ∈ s, w x * exp (-t * f x)

def heatValue (w f : X → ℝ) (s : Finset X) (t : ℝ) :=
  - log (heatSum w f s t) / t

theorem heat_atom (w f : X → ℝ) (s : Finset X) (t : ℝ)
    (hw : ∀ x, 0 < w x) {a : X} (ha : a ∈ s) :
    w a * exp (-t * f a) ≤ heatSum w f s t :=
  single_le_sum (f:=fun x => w x * exp (-t * f x))
    (fun x _ => mul_nonneg (hw x).le (exp_pos _).le) ha

theorem heat_bounds (w f : X → ℝ) (s : Finset X) {t d : ℝ}
    (ht : 0 < t) (hw : ∀ x, 0 < w x) (mass : ∑ x ∈ s, w x ≤ 1)
    (lo : ∀ x, d ≤ f x) {a : X} (ha : a ∈ s) :
    d ≤ heatValue w f s t ∧ heatValue w f s t ≤ f a - log (w a) / t := by
  have hb := heat_atom w f s t hw ha
  have hz := mul_pos (hw a) (exp_pos (-t * f a))
  have he : heatSum w f s t ≤ exp (-t*d) := by
    calc
      _ ≤ ∑ x ∈ s, w x * exp (-t*d) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (by nlinarith [lo i])) (hw _).le
      _ = (∑ x ∈ s, w x) * exp (-t*d) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le mass
  have hl := log_le_log hz hb
  have hu := log_le_log (hz.trans_le hb) he
  rw [log_mul (hw _).ne' (exp_pos _).ne',log_exp] at hl
  rw [log_exp] at hu
  unfold heatValue
  constructor
  · apply (le_div_iff₀ ht).mpr
    linarith
  · rw [le_sub_iff_add_le,← add_div]
    apply (div_le_iff₀ ht).mpr
    linarith

theorem heat_limit (w f : X → ℝ) (s : ℕ → Finset X) {d : ℝ}
    (hw : ∀ x, 0 < w x) (mass : ∀ n, ∑ x ∈ s n, w x ≤ 1)
    (exhaust : ∀ x, ∀ᶠ n in atTop, x ∈ s n)
    (hd : IsGLB (Set.range f) d) :
    Tendsto (fun n : ℕ => heatValue w f (s n) (n:ℝ)) atTop (𝓝 d) := by
  have lo : ∀ x, d ≤ f x := fun x => hd.1 ⟨x,rfl⟩
  have ep : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) :=
    eventually_atTop.mpr ⟨1,fun n h => by exact_mod_cast (show 0 < n by omega)⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨_,⟨x,rfl⟩,_⟩ := hd.exists_between (show d < d+1 by linarith)
    filter_upwards [ep,exhaust x] with n hn hx
    exact hb.trans_le (heat_bounds w f _ hn hw (mass n) lo hx).1
  · intro b hb
    obtain ⟨_,⟨x,rfl⟩,_,hx⟩ := hd.exists_between hb
    obtain ⟨m,hm⟩ := exists_nat_gt (-log (w x)/(b-f x))
    filter_upwards [ep,exhaust x,eventually_ge_atTop m] with n hn he hmn
    refine (heat_bounds w f _ hn hw (mass n) lo he).2.trans_lt ?_
    have he' := (div_lt_iff₀ (sub_pos.mpr hx)).mp
      (hm.trans_le (show (m:ℝ) ≤ n by exact_mod_cast hmn))
    rw [sub_lt_iff_lt_add,← sub_lt_iff_lt_add',lt_div_iff₀ hn]
    linarith

theorem heat_factor {E : Type*} [Fintype E] (t : ℝ) (c : E → ℝ) :
    exp (-t * ∑ e, c e) = ∏ e, exp (-t * c e) := by
  rw [Finset.mul_sum,Real.exp_sum]

theorem viable_glb {T : Type*} (f : T → ℝ) (a : X → T) {d : ℝ}
    (hd : IsGLB (Set.range f) d)
    (dense : ∀ y ε, 0 < ε → ∃ x, f (a x) < f y + ε) :
    IsGLB (Set.range (f ∘ a)) d := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact hd.1 ⟨a x,rfl⟩
  · intro b hb
    apply hd.2
    rintro _ ⟨y,rfl⟩
    by_contra! h
    obtain ⟨x,hx⟩ := dense y (b-f y) (by linarith)
    have he : b ≤ f (a x) := hb ⟨x,rfl⟩
    linarith
end ObsGeom
