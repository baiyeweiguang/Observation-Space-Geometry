import OSGFull.WidthObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open ObsGeom Finset
noncomputable section
namespace OSG.Width
variable {n d D : ℕ} {ε : ℝ}

def minDim (n : ℕ) (e : ℝ) := sInf {j : ℕ | width n j ≤ e}
def counts (e : ℝ) := {j : ℕ | ∃ n : ℕ, 0 < n ∧ minDim n e = j}
def dimension (e : ℝ) := sSup (counts e)

theorem budgets_nonempty (n d : ℕ) : (budgets n d).Nonempty := by
  refine ⟨1,zero_le_one,fun _ => 0,continuousOn_const,fun _ _ => 0,fun x hx s hs => ?_⟩
  have hp : 0 ≤ Hinge.profile x s := sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_zero,average,abs_of_nonneg (div_nonneg hp (by positivity))]
  by_cases hn : n=0
  · simp [hn]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  rw [one_mul]
  have hh (i : Fin n) : Hinge.value s (x i) ≤ 1 := by
    have h : max (s-x i) 0 ≤ 1 := max_le (by linarith [hs.2,(hx i).1]) zero_le_one
    exact (pow_le_pow_left₀ (le_max_right _ _) h 2).trans (by norm_num)
  simpa using sum_le_sum (s := univ) fun i _ => hh i

theorem width_anti (n : ℕ) (h : d ≤ D) : width n D ≤ width n d := by
  apply csInf_le_csInf (budgets_bdd n D) (budgets_nonempty n d)
  rintro e ⟨he,enc,hc,dec,ha⟩
  let j := Fin.castLEEmb h
  let pad := fun v : Knots d => fun k : Fin D => ∑ i, if j i=k then v i else 0
  have hp : Continuous pad := by
    apply continuous_pi
    intro k
    unfold pad
    apply continuous_finset_sum
    intro i _
    by_cases hi : j i=k
    · simp only [if_pos hi];exact continuous_apply i
    · simp only [if_neg hi];exact continuous_const
  refine ⟨he,pad ∘ enc,hp.comp_continuousOn hc,fun z => dec (z ∘ j),fun x hx s hs => ?_⟩
  have he' : pad (enc x) ∘ j = enc x := by funext i;simp [pad,j.injective.eq_iff]
  change |average x s - dec (pad (enc x) ∘ j) s| ≤ e
  rw [he']; exact ha x hx s hs

theorem dim_spec (he : 0 < ε) (n : ℕ) (D : ℕ) :
    minDim n ε ≤ D ↔ width n D ≤ ε := by
  have hh : {j : ℕ | width n j ≤ ε}.Nonempty :=
    ⟨n,(exact_width (le_refl n)).le.trans he.le⟩
  exact ⟨fun h => (width_anti n h).trans (Nat.sInf_mem hh),fun h => Nat.sInf_le h⟩

def rate (e : ℝ) : ℝ := e ^ (-(1/3:ℝ))

theorem rate_cube (he : 0 < ε) : rate ε ^ 3 = 1/ε := by
  unfold rate
  rw [← Real.rpow_mul_natCast he.le]
  norm_num
  exact Real.rpow_neg_one _

theorem rate_pos (he : 0 < ε) : 0 < rate ε := Real.rpow_pos_of_pos he _

theorem control (he : 0 < ε) :
    ∀ j ∈ counts ε, j ≤ 3 * ⌈2*rate ε⌉₊ - 1 := by
  let K := ⌈2*rate ε⌉₊
  have hs := rate_pos he
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  rintro _ ⟨n,hn,rfl⟩
  apply (dim_spec he n _).mpr
  apply (uniform_upper hk hn).trans
  have h₁ : (2*rate ε)^3 ≤ (K:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  rw [mul_pow,rate_cube he] at h₁
  apply (div_le_iff₀ (by positivity : 0 < 27*(K:ℝ)^3)).mpr
  have h₂ := mul_le_mul_of_nonneg_left h₁ he.le
  rw [← mul_assoc, mul_comm ε, mul_assoc,mul_one_div_cancel he.ne'] at h₂
  nlinarith

theorem dim_le (he : 0 < ε) :
    dimension ε ≤ 3*⌈2*rate ε⌉₊ - 1 :=
  csSup_le (show (counts ε).Nonempty from ⟨_,1,by decide,rfl⟩) (control he)

theorem min_le (he : 0 < ε) (hn : 0 < n) : minDim n ε ≤ dimension ε :=
  le_csSup ⟨_,control he⟩ ⟨n,hn,rfl⟩

theorem dim_upper (he : 0 < ε) (hu : ε ≤ 1) :
    (dimension ε : ℝ) ≤ 9*rate ε := by
  have hs : 1 ≤ rate ε := by
    apply (pow_le_pow_iff_left₀ zero_le_one (rate_pos he).le (by decide : 3 ≠ 0)).mp
    rw [one_pow,rate_cube he,one_le_div he];exact hu
  have hm : dimension ε ≤ 3*⌈2*rate ε⌉₊ := (dim_le he).trans (Nat.sub_le _ _)
  have hmc : (dimension ε : ℝ) ≤ 3*(⌈2*rate ε⌉₊:ℝ) := by exact_mod_cast hm
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*rate ε)]
end OSG.Width
