import OSGFull.Jet
open Filter
open scoped Topology
noncomputable section
namespace OSG.Jet
variable {ι : Type} [Fintype ι]
def moment (w d : ι → ℝ) (a : ℝ) (j : ℕ) := ∑ i, w i * (d i - a)^j
def exactValue (w d : ι → ℝ) := ∑ i, w i / (d i)^2
def third (w d : ι → ℝ) (a : ℝ) :=
  (a * moment w d a 0 - 2 * moment w d a 1) / a^3
def fourth (w d : ι → ℝ) (a : ℝ) :=
  (a^2 * moment w d a 0 - 2*a * moment w d a 1 + 3 * moment w d a 2) / a^4

theorem expansion (w d : ι → ℝ) (a : ℝ) (ha : a ≠ 0) (hd : ∀ i, d i ≠ 0) :
    let f := fun i => w i / (d i)^2
    let s := fun i => (d i-a)/a
    exactValue w d - third w d a = ∑ i, (s i)^2 * (3+2*s i) * f i ∧
    fourth w d a - exactValue w d =
      ∑ i, (s i * s i) * (s i * ((4+3*s i)*f i)) := by
  dsimp only [third,fourth,moment,exactValue]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_div]
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    have hi := hd i
  all_goals field_simp
  all_goals ring

theorem estimate (w d : ι → ℝ) (a τ : ℝ) (ha : 0 < a) (ht : τ < 1)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, |(d i-a)/a| ≤ τ) :
    0 ≤ exactValue w d - third w d a ∧
    exactValue w d - third w d a ≤ (3+2*τ)*τ^2*exactValue w d ∧
    |fourth w d a - exactValue w d| ≤ (4+3*τ)*τ^3*exactValue w d := by
  have hd (i : ι) : d i ≠ 0 := by
    intro h
    have t := hs i
    rw [h,zero_sub,neg_div,div_self ha.ne',abs_neg,abs_one] at t
    exact ht.not_ge t
  have he := expansion w d a ha.ne' hd
  rw [he.1,he.2]
  unfold exactValue
  rw [Finset.mul_sum,Finset.mul_sum]
  have lower (i : ι) := (abs_le.mp (hs i)).1
  have upper (i : ι) := (abs_le.mp (hs i)).2
  refine ⟨Finset.sum_nonneg fun i _ => ?_,Finset.sum_le_sum fun i _ => ?_,
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [lower i]))
      (div_nonneg (hw i) (sq_nonneg _))
  · apply mul_le_mul_of_nonneg_right _ (div_nonneg (hw i) (sq_nonneg _))
    rw [mul_comm (3+2*τ)]
    exact mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hs i) 2)
      (by linarith [upper i]) (by linarith [lower i]) (sq_nonneg _)
  · let s := (d i-a)/a
    have hn := div_nonneg (hw i) (sq_nonneg (d i))
    change |(s*s)*(s*((4+3*s)*(w i / d i^2)))| ≤ _
    rw [show s*s*(s*((4+3*s)*(w i / d i^2))) = (4+3*s)*s^3*(w i/d i^2) by ring,
      abs_mul,abs_of_nonneg hn,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (abs_le.mpr ⟨by unfold s; linarith [lower i],by unfold s;linarith [upper i]⟩)
      (pow_le_pow_left₀ (abs_nonneg _) (hs i) 3) (by positivity)
      (by linarith [(abs_nonneg _).trans (hs i)])) hn

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem truncation (w d : X → ι → ℝ) (a : X → ℝ)
    (ha : ContDiffAt ℝ 2 a 0) (ha₀ : a 0 = 1)
    (hw : ∀ i, ContDiffAt ℝ 2 (fun x => w x i) 0)
    (hd : ∀ i, ContDiffAt ℝ 2 (fun x => d x i) 0) (hd₀ : ∀ i, d 0 i = 1) :
    let F := fun x => exactValue (w x) (d x)
    let P := fun x => fourth (w x) (d x) (a x)
    P 0 = F 0 ∧ fderiv ℝ P 0 = fderiv ℝ F 0 ∧
      fderiv ℝ (fderiv ℝ P) 0 = fderiv ℝ (fderiv ℝ F) 0 := by
  let F := fun x => exactValue (w x) (d x)
  let P := fun x => fourth (w x) (d x) (a x)
  let s := fun i x => (d x i - a x)/a x
  let f := fun i x => w x i/(d x i)^2
  let g := fun i x => (4+3*s i x)*f i x
  let R := fun i x => (s i x*s i x)*(s i x*g i x)
  have hf (i) : ContDiffAt ℝ 2 (f i) 0 := (hw i).div ((hd i).pow 2) (by simp [hd₀])
  have hs (i) : ContDiffAt ℝ 2 (s i) 0 := ((hd i).sub ha).div ha (by simp [ha₀])
  have hg (i) : ContDiffAt ℝ 2 (g i) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul (hs i))).mul (hf i)
  have hr (i) : ContDiffAt ℝ 2 (R i) 0 := ((hs i).mul (hs i)).mul ((hs i).mul (hg i))
  have hz := series R hr (fun i => cubic (hs i) (hg i) (by simp [s,hd₀,ha₀]))
  have he : P - F =ᶠ[𝓝 0] fun x => ∑ i, R i x := by
    have hv : ∀ᶠ x in 𝓝 (0:X), ∀ i, d x i ≠ 0 :=
      eventually_all.mpr fun i => (hd i).continuousAt.eventually_ne (by simp [hd₀])
    filter_upwards [hv, ha.continuousAt.eventually_ne (show a 0 ≠ 0 by simp [ha₀])] with x h k
    exact (expansion (w x) (d x) (a x) k h).2
  have hF : ContDiffAt ℝ 2 F 0 := ContDiffAt.sum fun i _ => hf i
  have hP : ContDiffAt ℝ 2 P 0 := by
    apply ((ContDiffAt.sum (s := Finset.univ) fun i _ => hr i).add hF).congr_of_eventuallyEq
    filter_upwards [he] with x h
    exact sub_eq_iff_eq_add.mp h
  exact equality hP hF ⟨he.self_of_nhds.trans hz.1,hz.2.1.congr_of_eventuallyEq he,
    hz.2.2.congr_of_eventuallyEq he.fderiv⟩
end OSG.Jet
