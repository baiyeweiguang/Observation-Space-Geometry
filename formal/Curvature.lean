import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Curvature
noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

-- Normalized depth and disparity. z is Z/Zstar, b is nonzero.
theorem depthGN (z b : ℝ) (hz : z ≠ 0) (hb : b ≠ 0) :
    z - (b/z-b)/(-b/z^2) = z*(2-z) := by
  field_simp
  ring

theorem inverseGN (u b : ℝ) (hb : b ≠ 0) : u - (b*u-b)/b = 1 := by
  field_simp
  ring

def depth (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => depth z n * (2-depth z n)

theorem depthError (z : ℝ) (n : ℕ) :
    1 - depth z n = (1-z)^(2^n) := by
  induction n with
  | zero => simp [depth]
  | succ n ih =>
    rw [depth, pow_succ (2:ℕ), pow_mul, ← ih]
    ring

theorem exactBasin (z : ℝ) :
    ((∀ n, 0 < depth z n) ∧ Tendsto (depth z) atTop (𝓝 1)) ↔ 0 < z ∧ z < 2 := by
  constructor
  · rintro ⟨h,_⟩
    have h0 : 0 < z := h 0
    have h1 : 0 < z*(2-z) := h 1
    refine ⟨h0, ?_⟩
    by_contra! h2
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h0.le (sub_nonpos.mpr h2))) h1
  · rintro ⟨h0,h2⟩
    have ha : |1-z| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    constructor
    · intro n
      have h : |1-depth z n| < 1 := by
        rw [depthError, abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) ha (by positivity)
      linarith [(abs_lt.mp h).2]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) ha).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
      change Tendsto (fun n : ℕ => |1-z|^(2^n)) atTop (𝓝 0) at h
      apply h.congr
      intro n
      rw [Real.norm_eq_abs, abs_sub_comm (depth z n) 1, depthError, abs_pow]

-- An anchor with a second camera one unit behind it, unit target depth.
theorem reverseDepth (z : ℝ) (hz : z+1 ≠ 0) :
    z - (1/(z+1)-1/2)/(-1/(z+1)^2) = 1 - (z-1)^2/2 := by
  field_simp
  ring

theorem reverseRho (u : ℝ) (hu : 1+u ≠ 0) :
    u - (u/(1+u)-1/2)/(1/(1+u)^2) = 1 - (u-1)^2/2 := by
  field_simp
  ring

theorem reverseInterval {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    0 < 1-(z-1)^2/2 ∧ 1-(z-1)^2/2 ≤ 1 ∧
      |1-(1-(z-1)^2/2)| ≤ |1-z|/2 := by
  have hb : (z-1)^2 ≤ 1-z := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hu)]
  have he : 0 ≤ 1-(1-(z-1)^2/2) := by nlinarith [sq_nonneg (z-1)]
  rw [abs_of_nonneg he,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem reverseWitness :
    1 - ((1:ℝ)/4-1)^2/2 = 23/32 ∧ 1 - ((4:ℝ)-1)^2/2 = -7/2 := by norm_num

-- Projection along an arbitrary chart path, at a finite step.
theorem channelIdentity (p d y l u v a b t : ℝ)
    (hp : p = y*d) (hu : u = l*d+y*v) (hz : d+t*v+t^2*b ≠ 0) :
    (p+t*u+t^2*a)/(d+t*v+t^2*b) - (y+t*l) =
      t^2*(a-(y+t*l)*b-l*v)/(d+t*v+t^2*b) := by
  rw [hp,hu]
  field_simp
  ring

theorem coordinateError (x z m h : ℝ) (hh : x^2+z^2 ≤ h^2) :
    (x-m*z)^2 ≤ (1+m^2)*h^2 := by
  have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+m^2 by positivity)
  nlinarith [sq_nonneg (m*x+z)]

theorem channelBounds {u a l h t z b c : ℝ}
    (ha : |u-a| ≤ h) (hl : 0 < l) (hz : l ≤ z) (hb : z ≤ b)
    (hc : c = t^2*u/z) :
    t^2*max 0 (|a|-h)/b ≤ |c| ∧ |c| ≤ t^2*(|a|+h)/l := by
  have hp : 0 < z := lt_of_lt_of_le hl hz
  have hm := abs_le.mp (le_trans (abs_abs_sub_abs_le_abs_sub u a) ha)
  have hlo : max 0 (|a|-h) ≤ |u| := max_le (abs_nonneg _) (by linarith [hm.1])
  have hhi : |u| ≤ |a|+h := by linarith [hm.2]
  rw [hc, abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg (sq_nonneg t)]
  constructor
  · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlo (sq_nonneg t)) hp hb
  · exact div_le_div₀ (mul_nonneg (sq_nonneg _) ((abs_nonneg u).trans hhi))
      (mul_le_mul_of_nonneg_left hhi (sq_nonneg t)) hl hz

theorem energyInterval {ι : Type} (I : Finset ι) (l u d : ι → ℝ)
    (h : ∀ i ∈ I, 0 ≤ l i ∧ l i ≤ |d i| ∧ |d i| ≤ u i) :
    (∑ i ∈ I, l i ^ 2) ≤ ∑ i ∈ I, d i ^ 2 ∧
    (∑ i ∈ I, d i ^ 2) ≤ ∑ i ∈ I, u i ^ 2 := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb,_⟩ := h i hi
    simpa only [sq_abs] using pow_le_pow_left₀ ha hb 2
  · apply Finset.sum_le_sum
    intro i hi
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i hi).2.2 2

theorem signedDefect {ι : Type} (I : Finset ι) (m d : ι → ℝ) :
    (∑ i ∈ I, (m i+d i)^2) - (∑ i ∈ I, m i ^ 2) =
      (∑ i ∈ I, 2*m i*d i) + (∑ i ∈ I, d i ^ 2) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


-- A uniform directional margin on a sublevel set implies geometric cost decay.
theorem marginDecrease {r m u n g q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hn : 0 ≤ n) (hu : u ≤ q*(r-m)) (ht : n ≤ m+u)
    (hp : g = r^2-m^2) : n^2 ≤ r^2-(1-q)*g := by
  have h : n ≤ q*r+(1-q)*m := by linarith
  have hsq := pow_le_pow_left₀ hn h 2
  have hc : 0 ≤ q*(1-q)*(r-m)^2 :=
    mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1)) (sq_nonneg _)
  rw [hp]
  calc
    _ ≤ (q*r+(1-q)*m)^2 := hsq
    _ = r^2-(1-q)*(r^2-m^2) - q*(1-q)*(r-m)^2 := by ring
    _ ≤ _ := sub_le_self _ hc

theorem marginGap {q η E P m g : ℝ} (hq : q ≤ 1)
    (hp : P ≤ E-(1-q)*g) (hg : η*(E-m) ≤ g) :
    P-m ≤ (1-(1-q)*η)*(E-m) := by
  have h := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hq)
  linarith

theorem gapRate (a : ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ n, a (n+1) ≤ k*a n) (n : ℕ) : a n ≤ k^n*a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hk)

theorem gapLimit (a : ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k) (hu : k < 1)
    (hp : ∀ n, 0 ≤ a n) (h : ∀ n, a (n+1) ≤ k*a n) :
    Tendsto a atTop (𝓝 0) := by
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hk hu).mul_const (a 0)
  rw [zero_mul] at hb
  exact squeeze_zero hp (gapRate a hk h) hb

section Norm
variable {E : Type} [NormedAddCommGroup E]

theorem accept (r m d : E) (U : ℝ) (hU : ‖d‖ ≤ U) (h : U < ‖r‖-‖m‖) :
    ‖m+d‖ < ‖r‖ := by linarith [norm_add_le m d]

theorem reject (r m d : E) (L : ℝ) (hL : L ≤ ‖d‖) (h : ‖r‖+‖m‖ < L) :
    ‖r‖ < ‖m+d‖ := by
  have he : m+d-m = d := by abel
  have hb := norm_sub_le (m+d) m
  rw [he] at hb
  linarith

theorem chordBound (T : E → E) (s x : E) (k : ℝ)
    (hk : 0 ≤ k) (hs : T s = s)
    (hl : ∀ y, ‖y-s‖ ≤ ‖x-s‖ → ‖T y-T s‖ ≤ k*‖y-s‖)
    (hk1 : k ≤ 1) (n : ℕ) :
    ‖T^[n] x-s‖ ≤ k^n*‖x-s‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : k^n ≤ 1 := pow_le_one₀ hk hk1
    have hh := hl (T^[n] x) (ih.trans (mul_le_of_le_one_left (norm_nonneg _) hb))
    rw [hs] at hh
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih hk)


theorem chordLimit (T : E → E) (s x : E) (k : ℝ)
    (hk : 0 ≤ k) (hs : T s = s)
    (hl : ∀ y, ‖y-s‖ ≤ ‖x-s‖ → ‖T y-T s‖ ≤ k*‖y-s‖)
    (hk1 : k < 1) :
    Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 s) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk1).mul_const ‖x-s‖
  rw [zero_mul] at hb
  exact squeeze_zero (fun _ => norm_nonneg _) (chordBound T s x k hk hs hl hk1.le) hb

theorem chordPosterior (x y s : E) (k : ℝ) (hk : k < 1) (h : ‖y-s‖ ≤ k*‖x-s‖) :
    ‖x-s‖ ≤ ‖x-y‖/(1-k) := by
  have ht := norm_sub_le (x-y) (s-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev s y] at ht
  rw [le_div_iff₀ (sub_pos.mpr hk)]
  linarith

end Norm

section Rotations
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- No basis or dimension is fixed. The cross product in R^3 is one example.
theorem skewNorm (A : E →ₗ[ℝ] E) (h : ∀ x, ⟪x, A x⟫ = 0) (x : E) (t : ℝ) :
    ‖x‖ ≤ ‖x-t • A x‖ := by
  have H := norm_sub_sq_real x (t • A x)
  rw [real_inner_smul_right, h] at H
  nlinarith [sq_nonneg ‖t • A x‖, norm_nonneg (x-t • A x)]

theorem cayleyIsometry (A : E →ₗ[ℝ] E) (h : ∀ x, ⟪x,A x⟫ = 0)
    (x y : E) (t : ℝ) (hc : y-t • A y = x+t • A x) : ‖y‖ = ‖x‖ := by
  have he : y-x = t • A (y+x) := by
    rw [map_add, smul_add]
    rw [sub_eq_iff_eq_add] at hc
    conv_lhs => rw [hc]
    abel
  have h1 : ⟪y+x,y-x⟫ = 0 := by rw [he,real_inner_smul_right,h,mul_zero]
  rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y] at h1
  nlinarith [norm_nonneg x,norm_nonneg y]

theorem resolventBounds (A : E →ₗ[ℝ] E) (h : ∀ x, ⟪x,A x⟫ = 0)
    (w k : E) (a : ℝ) (hw : w-a • A w = k) :
    ‖w‖ ≤ ‖k‖ ∧ ‖w-k‖ ≤ |a| * ‖A k‖ := by
  constructor
  · simpa only [hw] using skewNorm A h w a
  · have eq : w-k-a • A (w-k) = a • A k := by
      rw [map_sub, smul_sub]
      calc
        _ = (w-a • A w)-k+a • A k := by abel
        _ = _ := by rw [hw]; abel
    have hb := skewNorm A h (w-k) a
    rw [eq, norm_smul,Real.norm_eq_abs] at hb
    exact hb

-- The implicit Cayley equation gives the exact scaled term, without dividing by t.
theorem cayleyJet (A : E →ₗ[ℝ] E) (q v y : E) (t : ℝ)
    (hc : y-(t/2) • A y = (q+t • v)+(t/2) • A (q+t • v)) :
    let d := y-(q+t • (v+A q))
    d-(t/2) • A d = t^2 • (A v+(1/2:ℝ) • A (A q)) := by
  dsimp only
  calc
    _ = (y-(t/2) • A y) - (q+t • (v+A q)) + (t/2) • A (q+t • (v+A q)) := by
      rw [map_sub,smul_sub]
      abel
    _ = _ := by
      rw [hc]
      simp only [map_add,map_smul]
      module

theorem worldCenter (A : E →ₗ[ℝ] E) (q v : E) :
    A (v-A q)+(1/2:ℝ) • A (A q) = A (v-(1/2:ℝ) • A q) := by
  simp only [map_sub,map_smul]
  module

theorem productTerm (r h t : ℝ) (u v : E) :
    (r+t*h) • (u+t • v) = r • u+t • (r • v+h • u)+t^2 • (h • v) := by
  module

omit [InnerProductSpace ℝ E] in
theorem addRadius (w r : E) (K M : ℝ) (hw : ‖w‖ ≤ K) (hr : ‖r‖ ≤ M) :
    ‖w+r‖ ≤ K+M := (norm_add_le _ _).trans (add_le_add hw hr)

omit [InnerProductSpace ℝ E] in
theorem pathBound (e : ℕ → E) (m : ℕ → ℝ)
    (h0 : e 0 = 0) (h : ∀ i, ‖e (i+1)‖ ≤ ‖e i‖ + m i) (n : ℕ) :
    ‖e n‖ ≤ ∑ i ∈ Finset.range n, m i := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (h n).trans (add_le_add ih le_rfl)

theorem predictorDecrease (r g : E) (t : ℝ) (h : ⟪r,g⟫ = -‖g‖^2) :
    ‖r‖^2-‖r+t • g‖^2 = t*(2-t)*‖g‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem chordMetric (T : E → E) (x s : E) (k : ℝ)
    (h : ∀ v, |⟪v, T x-T s⟫| ≤ k*‖v‖*‖x-s‖) :
    ‖T x-T s‖ ≤ k*‖x-s‖ := by
  have he := h (T x-T s)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at he
  by_cases hz : T x-T s = 0
  · have H := h (x-s)
    rw [hz,inner_zero_right,abs_zero] at H
    rw [hz,norm_zero]
    by_cases hx : x-s = 0
    · simp [hx]
    · exact nonneg_of_mul_nonneg_left H (norm_pos_iff.mpr hx)
  · exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.mpr hz)

omit [InnerProductSpace ℝ E] in
theorem cubicBound (T : E → E) (s x : E) (C : ℝ) (hc : 0 ≤ C) (hs : T s = s)
    (hl : ∀ y, ‖y-s‖ ≤ ‖x-s‖ → ‖T y-T s‖ ≤ (C*‖x-s‖)*‖y-s‖)
    (hk1 : C*‖x-s‖ ≤ 1) :
    ‖T (T x)-s‖ ≤ C^2*‖x-s‖^3 := by
  have hb := chordBound T s x (C*‖x-s‖) (by positivity) hs hl hk1 2
  rw [show C^2*‖x-s‖^3 = (C*‖x-s‖)^2*‖x-s‖ by ring]
  exact hb


omit [InnerProductSpace ℝ E] in
theorem quarticBound (T : E → E) (s x : E) (C : ℝ) (hc : 0 ≤ C) (hs : T s = s)
    (hl : ∀ y, ‖y-s‖ ≤ ‖x-s‖ → ‖T y-T s‖ ≤ (C*‖x-s‖)*‖y-s‖)
    (hk1 : C*‖x-s‖ ≤ 1) :
    ‖T (T (T x))-s‖ ≤ C^3*‖x-s‖^4 := by
  have hb := chordBound T s x (C*‖x-s‖) (by positivity) hs hl hk1 3
  rw [show C^3*‖x-s‖^4 = (C*‖x-s‖)^3*‖x-s‖ by ring]
  exact hb

theorem cayleyTranspose (A : E →ₗ[ℝ] E) (h : ∀ x, ⟪x,A x⟫ = 0) (x y : E) (r : ℝ) :
    ⟪r • (x+A x),y⟫ = ⟪x,r • (y-A y)⟫ := by
  have hb := h (x+y)
  rw [map_add,inner_add_right,inner_add_left,inner_add_left,h,h,real_inner_comm (A x) y] at hb
  rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right]
  congr 1
  linarith


theorem pointProjection (r u v : E) (h : ⟪r+u,v-u⟫ = 0) :
    ‖r+v‖^2 = ‖r+u‖^2 + ‖v-u‖^2 := by
  have he := norm_add_sq_real (r+u) (v-u)
  rw [show r+u+(v-u) = r+v by abel,h] at he
  linarith

theorem linearImprovement (r u : E) (h : ⟪r+u,u⟫ = 0) :
    ‖r‖^2 - ‖r+u‖^2 = ‖u‖^2 := by
  rw [inner_add_left,real_inner_self_eq_norm_sq] at h
  rw [norm_add_sq_real]
  linarith

end Rotations

-- Adjoint of the anchor map, after base and trial rotations have been removed.
theorem anchorAdjoint (x y X Y r a b c u v w : ℝ) :
    a*(r*(u-x*w)+r^2*X*w)+b*(r*(v-y*w)+r^2*Y*w)+c*r^2*w =
      r*a*u+r*b*v+r*(r*(c+X*a+Y*b)-x*a-y*b)*w := by ring

-- The same inverse point block can be used when a second right hand side is added.
theorem pointBacksub (D G H d p k : ℝ) (h : D ≠ 0) :
    -(G+H*d)/D - (k+H*p)/D = -(G+H*(d+p))/D - k/D := by
  field_simp
  ring


-- A nonzero fixed-point derivative is compatible with linear convergence.
theorem twoPass (a x b s : ℝ) (hs : a*s+b=s) :
    (a*(a*x+b)+b)-s = a^2*(x-s) := by
  linear_combination (a+1)*hs


end
end Curvature
