import ObsGeom.TraceLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Bounds on the finite univariate Hankel pencil. Its rows are monomials in
the scalar heat weight, not all monomials in reconstruction coordinates. -/
noncomputable section
namespace ObsGeom
open Finset Real
variable {X : Type*}

def atomMoment (s : Finset X) (w h : X → ℝ) (n : ℕ) := ∑ x ∈ s, w x * h x ^ n

theorem moment_pos (s : Finset X) (w h : X → ℝ) (hs : s.Nonempty)
    (hw : ∀ x, 0 < w x) (hh : ∀ x, 0 < h x) (n : ℕ) :
    0 < atomMoment s w h n :=
  sum_pos (fun x _ => mul_pos (hw x) (pow_pos (hh x) _)) hs

theorem moment_heat (s : Finset X) (w f : X → ℝ) (n : ℕ) :
    atomMoment s w (fun x => exp (-f x)) n = heatSum w f s (n:ℝ) := by
  unfold atomMoment heatSum
  apply sum_congr rfl
  intro x _
  rw [← Real.exp_nat_mul, mul_neg, neg_mul]

theorem moment_log_convex (s : Finset X) (w h : X → ℝ)
    (hw : ∀ x, 0 < w x) (hh : ∀ x, 0 < h x) (n : ℕ) :
    (atomMoment s w h (n+1))^2 ≤ atomMoment s w h n * atomMoment s w h (n+2) := by
  have step (x y : X) : 2 * (w x*h x^(n+1)) * (w y*h y^(n+1)) ≤
      (w x*h x^n)*(w y*h y^(n+2)) + (w x*h x^(n+2))*(w y*h y^n) := by
    have z := mul_nonneg (mul_pos (mul_pos (hw x) (pow_pos (hh x) n))
      (mul_pos (hw y) (pow_pos (hh y) n))).le (sq_nonneg (h x-h y))
    rw [pow_add,pow_add,pow_add,pow_add,pow_one,pow_one]
    linarith
  have aux := sum_le_sum (s:=s) (fun x _ => sum_le_sum (s:=s) (fun y _ => step x y))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at aux
  unfold atomMoment
  nlinarith only [aux]

theorem moment_ratio_root (m : ℕ → ℝ) (hp : ∀ n, 0 < m n) (h0 : m 0 ≤ 1)
    (hc : ∀ n, m (n+1)^2 ≤ m n*m (n+2)) (n : ℕ) :
    m n ≤ (m (n+1)/m n)^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have inc : m (n+1)/m n ≤ m (n+2)/m (n+1) := by
      rw [div_le_div_iff₀ (hp n) (hp _),mul_comm _ (m n),← pow_two]; exact hc n
    calc
      m (n+1) = m n * (m (n+1)/m n) := (mul_div_cancel₀ _ (hp n).ne').symm
      _ ≤ (m (n+1)/m n) ^ n * (m (n+1)/m n) :=
        mul_le_mul_of_nonneg_right ih (div_pos (hp _) (hp _)).le
      _ = (m (n+1)/m n) ^ (n+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (div_pos (hp _) (hp _)).le inc _

def polyAt {r : ℕ} (c : Fin (r+1) → ℝ) (x : ℝ) := ∑ i, c i * x ^ i.val

theorem hankel_form (s : Finset X) (w h : X → ℝ) {r : ℕ}
    (c : Fin (r+1) → ℝ) (b : ℕ) :
    (∑ i, ∑ j, c i * c j * atomMoment s w h (i.val + j.val + b)) =
    ∑ x ∈ s, w x * h x ^ b * (polyAt c (h x))^2 := by
  simp only [atomMoment, mul_sum]
  rw [show (∑ i, ∑ j, ∑ x ∈ s, c i*c j*(w x*h x^(i.val+j.val+b))) =
      (∑ x ∈ s, ∑ i, ∑ j, c i*c j*(w x*h x^(i.val+j.val+b))) by
        simp_rw [sum_comm (s:=univ) (t:=s)]]
  apply sum_congr rfl
  intro x _
  simp only [polyAt,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pow_add,pow_add]
  ring

theorem pencil_bound (s : Finset X) (w h p : X → ℝ) {a : ℝ}
    (hw : ∀ x, 0 < w x) (ha : ∀ x, h x ≤ a) :
    (∑ x ∈ s, w x*h x*(p x)^2) ≤ a*(∑ x ∈ s, w x*(p x)^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_comm (w x) (h x),mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha x) (mul_nonneg (hw x).le (sq_nonneg _))

theorem moment_test (s : Finset X) (w h : X → ℝ) (n : ℕ) :
    (∑ x ∈ s, w x*h x*(h x ^ n)^2) = atomMoment s w h (2*n+1) ∧
    (∑ x ∈ s, w x*(h x ^ n)^2) = atomMoment s w h (2*n) := by
  constructor <;> apply sum_congr rfl <;> intro x _ <;>
    simp only [pow_succ,mul_comm 2 n,pow_mul]; ring

def heatSpectrum (s : Finset X) (w h : X → ℝ) (n : ℕ) : Set ℝ :=
  {a | ∃ c : Fin (n+1) → ℝ, 0 < (∑ x ∈ s, w x * (polyAt c (h x))^2) ∧
    a = (∑ x ∈ s, w x * h x * (polyAt c (h x))^2) /
      (∑ x ∈ s, w x * (polyAt c (h x))^2)}

theorem monomial_member (s : Finset X) (w h : X → ℝ) (n : ℕ)
    (hs : s.Nonempty) (hw : ∀ x, 0 < w x) (hh : ∀ x, 0 < h x) :
    atomMoment s w h (2*n+1) / atomMoment s w h (2*n) ∈ heatSpectrum s w h n := by
  let c : Fin (n+1) → ℝ := Pi.single (Fin.last n) 1
  have e (x : ℝ) : polyAt c x = x^n := by
    simp [polyAt,c,Pi.single_apply]
  refine ⟨c,?_,?_⟩
  · simp_rw [e,(moment_test s w h n).2]
    exact moment_pos _ _ _ hs hw hh _
  · simp_rw [e,(moment_test s w h n).1,(moment_test s w h n).2]

theorem trace_sandwich (s : Finset X) (w f : X → ℝ) {d a : ℝ} {n : ℕ}
    (hn : 0 < n) (hs : s.Nonempty) (hw : ∀ x, 0 < w x) (mass : ∑ x ∈ s, w x ≤ 1)
    (lo : ∀ x, d ≤ f x)
    (top : IsLUB (heatSpectrum s w (fun x => exp (-f x)) n) a) :
    d ≤ -log a ∧ -log a ≤ heatValue w f s ((2*n:ℕ):ℝ) := by
  let h (x : X) := exp (-f x)
  have hh (x) : 0 < h x := exp_pos _
  have hp := moment_pos s w h hs hw hh
  have high : a ≤ exp (-d) := by
    apply top.2
    rintro _ ⟨c,hc,rfl⟩
    exact (div_le_iff₀ hc).mpr (pencil_bound s w h (fun x => polyAt c (h x)) hw
      (fun x => exp_le_exp.mpr (neg_le_neg (lo x))))
  have low := top.1 (monomial_member s w h n hs hw hh)
  have ha : 0 < a := (div_pos (hp _) (hp _)).trans_le low
  constructor
  · have ll := log_le_log ha high
    rw [log_exp] at ll; linarith
  · have hc := moment_ratio_root _ hp (by simpa [atomMoment] using mass)
      (moment_log_convex s w h hw hh) (2*n)
    have hy := log_le_log (hp (2*n)) (hc.trans (pow_le_pow_left₀
      (div_pos (hp _) (hp _)).le low _))
    unfold h at hy
    rw [moment_heat,log_pow] at hy
    unfold heatValue
    apply (le_div_iff₀ (by positivity : 0 < ((2*n:ℕ):ℝ))).mpr
    linarith

theorem constrained_spectral_limit (s : ℕ → Finset X) (w f : X → ℝ) (a : ℕ → ℝ)
    {d : ℝ} (hw : ∀ x, 0 < w x) (mass : ∀ n, ∑ x ∈ s n, w x ≤ 1)
    (hs : ∀ n, (s n).Nonempty) (exhaust : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ s n)
    (hd : IsGLB (Set.range f) d)
    (top : ∀ n, IsLUB (heatSpectrum (s n) w (fun x => exp (-f x)) n) (a n)) :
    Filter.Tendsto (fun n => -log (a n)) Filter.atTop (nhds d) := by
  have lo : ∀ x, d ≤ f x := fun x => hd.1 ⟨x,rfl⟩
  have step (n : ℕ) (hn : 0 < n) := trace_sandwich (s n) w f hn (hs n) hw (mass n) lo (top n)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hb.trans_le (step n hn).1
  · intro b hb
    obtain ⟨_,⟨x,rfl⟩,_,hx⟩ := hd.exists_between hb
    obtain ⟨m,hm⟩ := exists_nat_gt (-log (w x)/(b-f x))
    filter_upwards [Filter.eventually_ge_atTop 1,exhaust x,Filter.eventually_ge_atTop m] with n hn he hmn
    have ht : 0 < ((2*n:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*n by omega)
    refine ((step n hn).2.trans (heat_bounds w f _ ht hw (mass n) lo he).2).trans_lt ?_
    have he' := (div_lt_iff₀ (sub_pos.mpr hx)).mp
      (hm.trans_le (show (m:ℝ) ≤ ((2*n:ℕ):ℝ) by exact_mod_cast (show m ≤ 2*n by omega)))
    rw [sub_lt_iff_lt_add,← sub_lt_iff_lt_add',lt_div_iff₀ ht]
    linarith
end ObsGeom
