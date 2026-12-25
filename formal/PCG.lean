import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Canonical channel inequalities and their pullback. SVD and the projection
   Jacobian are supplied as mathematical hypotheses, not computed in Lean. -/
namespace PCG
noncomputable section
def mode (s x y : ℝ) := x^2 + y^2 + 2*s*x*y
def keep (q s : ℝ) := if q < s then s else 0
def encloses (q a b : ℝ) : Prop := (1-q)*b ≤ a ∧ a ≤ (1+q)*b

theorem modeNonneg (s x y : ℝ) (hs : 0 ≤ s) (hb : s ≤ 1) :
    0 ≤ mode s x y := by
  unfold mode
  nlinarith [mul_nonneg hs (sq_nonneg (x+y)), mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem equalTerm {q e : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e) : encloses q e e := by
  unfold encloses
  constructor <;> nlinarith [mul_nonneg hq he]

theorem discard {q s : ℝ} (x y : ℝ) (hs : 0 ≤ s) (h : s ≤ q) :
    encloses q (mode s x y) (mode 0 x y) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have h₂ := mul_nonneg hs (sq_nonneg (x+y))
  have h₃ := mul_nonneg hs (sq_nonneg (x-y))
  unfold encloses mode
  constructor <;> linarith

theorem truncate {q s : ℝ} (x y : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hb : s ≤ 1) :
    encloses q (mode s x y) (mode (keep q s) x y) := by
  unfold keep
  split
  · exact equalTerm hq (modeNonneg s x y hs hb)
  · next h => exact discard x y hs (le_of_not_gt h)

theorem twoTests {q a b : ℝ} (h₁ : 0 ≤ q*b + (a-b)) (h₂ : 0 ≤ q*b - (a-b)) :
    encloses q a b := by
  unfold encloses
  constructor <;> linarith

theorem sumTerms {ι : Type} (I : Finset ι) {q : ℝ} (a b : ι → ℝ)
    (h : ∀ i ∈ I, encloses q (a i) (b i)) :
    encloses q (∑ i ∈ I, a i) (∑ i ∈ I, b i) := by
  unfold encloses
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),
    Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

theorem patch {a b c q : ℝ} (hq : 0 ≤ q) (h : encloses q a b) (hc : 0 ≤ c) :
    encloses q (a+c) (b+c) := by
  have t := equalTerm hq hc
  unfold encloses at *
  constructor <;> linarith [h.1,h.2,t.1,t.2]

theorem world {ι X : Type} (I : Finset ι) (q : ℝ) (hq : 0 ≤ q)
    (a b : ι → X → ℝ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ i ∈ I, ∀ x, encloses q (a i x) (b i x)) (x : X) :
    encloses q ((∑ i ∈ I, a i x)+f x) ((∑ i ∈ I, b i x)+f x) := by
  apply patch hq _ (hf x)
  exact sumTerms I (fun i => a i x) (fun i => b i x) (fun i hi => h i hi x)

theorem rayleigh {a b q : ℝ} (hb : 0 < b) (h : encloses q a b) :
    1-q ≤ a/b ∧ a/b ≤ 1+q :=
  ⟨(le_div_iff₀ hb).2 h.1, (div_le_iff₀ hb).2 h.2⟩

theorem condition {q hi lo : ℝ} (hq : 0 ≤ q) (ht : q < 1)
    (ha : hi ≤ 1+q) (hb : 1-q ≤ lo) : hi/lo ≤ (1+q)/(1-q) := by
  have hp : 0 < 1-q := by linarith
  apply (div_le_div_iff₀ (lt_of_lt_of_le hp hb) hp).2
  exact (mul_le_mul_of_nonneg_right ha hp.le).trans (mul_le_mul_of_nonneg_left hb (by linarith))

theorem target : (1+(11:ℝ)/20) / (1-11/20) = 31/9 := by norm_num

theorem cannotDrop {s q : ℝ} (h : q < s) :
    ¬ encloses q (mode s 1 1) (mode 0 1 1) := by
  intro t
  unfold encloses mode at t
  linarith [t.2]

theorem recoverLandmark (a t z : ℝ) :
    a + z^2 + 2*z*t = (a-t^2) + (z+t)^2 := by ring

theorem landmarkMinimum (a t z : ℝ) :
    a-t^2 ≤ a+z^2+2*z*t := by
  rw [recoverLandmark]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem pairEnergy (n u : ℝ) :
    u^2+(n-u)^2 = n^2/2 + 2*(u-n/2)^2 := by ring

theorem trackEnergy (n : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)-u)^2) =
    (n:ℝ)*((n:ℝ)^2-1)/12 + n*(u-((n:ℝ)-1)/2)^2 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Finset.sum_range_succ,h]
    push_cast
    ring

theorem growth {C b f n : ℝ} (hb : 0 < b)
    (hf : 0 ≤ f) (h : b ≤ C*n) :
    1 + f/(C*n) ≤ (b+f)/b := by
  rw [add_div,div_self hb.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hf hb h)

theorem allChannels {ι : Type} (I : Finset ι) (q : ℝ) (hq : 0 ≤ q)
    (s x y : ι → ℝ) (hs : ∀ i ∈ I, 0 ≤ s i ∧ s i ≤ 1)
    (f : ℝ) (hf : 0 ≤ f)
    (hd : 0 < (∑ i ∈ I, mode (keep q (s i)) (x i) (y i))+f) :
    let R := ((∑ i ∈ I, mode (s i) (x i) (y i))+f) /
      ((∑ i ∈ I, mode (keep q (s i)) (x i) (y i))+f)
    1-q ≤ R ∧ R ≤ 1+q := by
  apply rayleigh hd
  apply patch hq _ hf
  exact sumTerms I (fun i => mode (s i) (x i) (y i))
    (fun i => mode (keep q (s i)) (x i) (y i))
    (fun i hi => truncate (x i) (y i) hq (hs i hi).1 (hs i hi).2)

theorem pairLower (n u : ℝ) : n^2/2 ≤ u^2+(n-u)^2 := by
  rw [pairEnergy]
  exact le_add_of_nonneg_right (by positivity)

theorem trackLower (n : ℕ) (u : ℝ) :
    (n:ℝ)*((n:ℝ)^2-1)/12 ≤ (∑ i ∈ Finset.range n, ((i:ℝ)-u)^2) := by
  rw [trackEnergy]
  exact le_add_of_nonneg_right (by positivity)

theorem longGrowth {C b f n : ℝ} (hC : 0 < C) (hn : 0 < n)
    (h1 : 1 ≤ n) (hb : 0 < b) (h : b ≤ C*n)
    (hf : n*(n^2-1)/12 ≤ f) :
    1+(n^2-1)/(12*C) ≤ (b+f)/b := by
  have hpos : 0 ≤ n*(n^2-1)/12 :=
    div_nonneg (mul_nonneg hn.le (by nlinarith)) (by norm_num)
  apply le_trans _ (growth hb (hpos.trans hf) h)
  have heq : (n^2-1)/(12*C) = (n*(n^2-1)/12)/(C*n) := by field_simp
  rw [heq]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hf (by positivity))

/- Independent local minima use a larger feasible set for the point update. -/
theorem sharedGap {ι U : Type} (I : Finset ι) (a : ι → U → ℝ)
    (u : ι → U) (z : U) (h : ∀ i ∈ I, ∀ v, a i (u i) ≤ a i v) :
    0 ≤ (∑ i ∈ I, a i z) - (∑ i ∈ I, a i (u i)) := by
  exact sub_nonneg.mpr (Finset.sum_le_sum fun i hi => h i hi z)

/- A small omitted correction can be charged to a relative budget. -/
theorem budget {a b f q γ : ℝ} (h : encloses q a b) (hb : 0 < b)
    (hf : 0 ≤ f) (hu : f ≤ γ*b) :
    1-q ≤ (a+f)/b ∧ (a+f)/b ≤ 1+q+γ := by
  constructor
  · exact (le_div_iff₀ hb).2 (h.1.trans (le_add_of_nonneg_right hf))
  · apply (div_le_iff₀ hb).2
    rw [add_mul]
    exact add_le_add h.2 hu

theorem outlierFactor {t Λ : ℝ} (hp : 0 < Λ) (ht : 0 ≤ t) (h : t ≤ Λ) :
    0 ≤ 1-t/Λ ∧ 1-t/Λ ≤ 1 := by
  exact ⟨sub_nonneg.mpr ((div_le_one hp).2 h),
    sub_le_self _ (div_nonneg ht hp.le)⟩

theorem deflate {ι : Type} (I : Finset ι) (t : ℝ) (Λ : ι → ℝ)
    (ht : 0 ≤ t) (h : ∀ i ∈ I, 0 < Λ i ∧ t ≤ Λ i) :
    0 ≤ (∏ i ∈ I, (1-t/Λ i)) ∧ (∏ i ∈ I, (1-t/Λ i)) ≤ 1 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have m := h a (Finset.mem_insert_self _ _)
    have u := outlierFactor m.1 ht m.2
    have v := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg u.1 v.1, (mul_le_of_le_one_left v.1 u.2).trans v.2⟩

theorem rowBudget {ι : Type} (I : Finset ι) {a b f q : ℝ} (h : encloses q a b)
    (hb : 0 < b) (hf : 0 ≤ f) (cost charge : ι → ℝ)
    (hm : f ≤ ∑ i ∈ I, cost i) (hu : ∀ i ∈ I, cost i ≤ charge i * b) :
    1-q ≤ (a+f)/b ∧ (a+f)/b ≤ 1+q+(∑ i ∈ I, charge i) := by
  apply budget h hb hf
  rw [Finset.sum_mul]
  exact hm.trans (Finset.sum_le_sum hu)

theorem weakCondition {q γ hi lo : ℝ} (hq : 0 ≤ q) (ht : q < 1) (hg : 0 ≤ γ)
    (ha : hi ≤ 1+q+γ) (hb : 1-q ≤ lo) : hi/lo ≤ (1+q+γ)/(1-q) := by
  have hp : 0 < 1-q := by linarith
  apply (div_le_div_iff₀ (lt_of_lt_of_le hp hb) hp).2
  exact (mul_le_mul_of_nonneg_right ha hp.le).trans
    (mul_le_mul_of_nonneg_left hb (by linarith))

end
end PCG
