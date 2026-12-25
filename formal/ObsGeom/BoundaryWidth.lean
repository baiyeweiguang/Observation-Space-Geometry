import ObsGeom.BoundaryHinge
import ObsGeom.FrameCone

noncomputable section
namespace ObsGeom

def bwH (a s : ℝ) := (max (s-a) 0)^2

theorem bw_affine {a b s : ℝ} (ha : a ≤ s) (hb : b ≤ s) :
    bwH a s - bwH b s = 2*(b-a)*s + (a^2-b^2) := by
  unfold bwH
  rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
  ring

theorem bw_cell (u v l w : ℝ) (hw : 0 ≤ w) (q : ℝ) :
    let D := fun s => u*s+v+q*(bwH l s - bwH (l+w) s)
    D l - 2*D (l+w/2) + D (l+w) = q*w^2/2 := by
  dsimp [bwH]
  rw [sub_self,sub_self,max_self,max_eq_right (show l-(l+w) ≤ 0 by linarith),
    max_eq_left (show 0 ≤ l+w/2-l by linarith),
    max_eq_right (show l+w/2-(l+w) ≤ 0 by linarith),
    max_eq_left (show 0 ≤ l+w-l by linarith)]
  ring

theorem bw_collision (f g r : ℝ → ℝ) (l w q e : ℝ)
    (hc : (f l-g l) - 2*(f (l+w/2)-g (l+w/2)) + (f (l+w)-g (l+w)) = q*w^2/2)
    (hf : ∀ s ∈ Set.Icc l (l+w), |f s-r s| ≤ e)
    (hg : ∀ s ∈ Set.Icc l (l+w), |g s-r s| ≤ e) (hw : 0 ≤ w) :
    q*w^2 ≤ 16*e := by
  have big : ∀ s ∈ Set.Icc l (l+w), -2*e ≤ f s - g s ∧ f s - g s ≤ 2*e := by
    intro s hs
    obtain ⟨a,b⟩ := abs_le.mp (hf s hs)
    obtain ⟨c,d⟩ := abs_le.mp (hg s hs)
    constructor <;> linarith
  have a := (big l ⟨le_rfl,by linarith⟩).2
  have b := (big (l+w/2) ⟨by linarith,by linarith⟩).1
  have c := (big (l+w) ⟨by linarith,le_rfl⟩).2
  linarith

variable {ι : Type*}

def bwQ (I : Finset ι) (p x : ι → ℝ) (s : ℝ) :=
  (∑ i ∈ I, p i)*s^2 - 2*s*(∑ i ∈ I, p i*x i) + ∑ i ∈ I, p i*(x i)^2

theorem bw_moments (I : Finset ι) (p x : ι → ℝ) (s : ℝ) :
    bwQ I p x s = ∑ i ∈ I, p i*(s-x i)^2 := by
  unfold bwQ
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def bwCost (I : Finset ι) (p x : ι → ℝ) (s : ℝ) :=
  ∑ i ∈ I, p i * bwH (x i) s

theorem bw_left (I : Finset ι) (p x : ι → ℝ) (s : ℝ)
    (h : ∀ i ∈ I, s ≤ x i) : bwCost I p x s = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [bwH,max_eq_right (sub_nonpos.mpr (h i hi))]

theorem bw_right (I : Finset ι) (p x : ι → ℝ) (s : ℝ)
    (h : ∀ i ∈ I, x i ≤ s) : bwCost I p x s = bwQ I p x s := by
  rw [bw_moments]
  apply Finset.sum_congr rfl
  intro i hi
  rw [bwH,max_eq_left (sub_nonneg.mpr (h i hi))]

theorem bw_mixed (I : Finset ι) (p x : ι → ℝ) {s l r z : ℝ}
    (h : ∀ i ∈ I, l ≤ x i ∧ x i ≤ r) (hw : ∀ i ∈ I, 0 ≤ p i)
    (hl : l ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) (hu : z ≤ 1) :
    |bwCost I p x s - z * bwQ I p x s| ≤ (∑ i ∈ I, p i)*(r-l)^2 := by
  have h0 : 0 ≤ bwCost I p x s := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw _ hi) (sq_nonneg _)
  have h1 : bwCost I p x s ≤ bwQ I p x s := by
    rw [bw_moments]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    unfold bwH
    rcases le_total (s-x i) 0 with hn|hn
    · rw [max_eq_right hn,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left hn]
  have h2 : bwQ I p x s ≤ (∑ i ∈ I, p i)*(r-l)^2 := by
    rw [bw_moments,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨a,b⟩ := h i hi
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) (hw i hi)
  have h3 := mul_nonneg hz (h0.trans h1)
  have h4 := mul_le_of_le_one_left (h0.trans h1) hu
  rw [abs_le]
  constructor <;> linarith

theorem bw_mass_span {m d h : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (he : m+d = h) :
    27*m*d^2 ≤ 4*h^3 := by
  rw [← he]
  linarith [mul_nonneg (sq_nonneg (2*m-d)) (show 0 ≤ m+4*d by linarith)]

end ObsGeom
