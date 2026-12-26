import OSGFull.ExposureLocal
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace OSG.Exposure
variable {I : Type} [Fintype I]

def biased (m : ℝ) (v d : I → ℝ) := sqerr (d - m⁻¹ • v)

theorem expansion {m : ℝ} (hm : 0 < m) (v d : I → ℝ) :
    m * biased m v d = m*sqerr d - 2*(v ⬝ᵥ d) + sqerr v/m := by
  unfold biased sqerr
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
      dotProduct_smul,dotProduct_smul,dotProduct_comm d v]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem cauchy (v d : I → ℝ) : 2*(v ⬝ᵥ d) ≤ sqerr v + sqerr d := by
  have h := (sq_nonneg _).trans (sqbound (v - d))
  unfold sqerr at *
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm d v] at h
  linarith

variable {Y : Type} {X : Type} [NormedAddCommGroup X]

/-- A vanishing error localizes the variables in any prescribed chart
    neighbourhood. The cost and the private assignments may vary independently. -/
def converges (H : X → I → ℝ) (d : Y → I → ℝ) (q : X → ℝ)
    (legal target : Y → ℝ → Prop) : Prop :=
  ∀ (u : ℕ → Y) (a : ℕ → ℝ), (∀ n, legal (u n) (a n)) →
    Tendsto (fun n => d (u n)) atTop (𝓝 0) →
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      H (x n) = d (u n) ∧ q (x n) ≤ a n ∧ (x n = 0 → a n = q 0 → target (u n) (a n))

theorem uniform {H : X → I → ℝ} {d : Y → I → ℝ} {q : X → ℝ}
    {legal target : Y → ℝ → Prop} (h : converges H d q legal target)
    (P : X → Prop) (hu : ∀ᶠ x in 𝓝 (0:X), P x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y a, legal y a → ‖d y‖ < δ →
      ∃ x, P x ∧ H x = d y ∧ q x ≤ a ∧ (x = 0 → a = q 0 → target y a) := by
  by_contra! hn
  choose u a hv hm hx using fun n : ℕ => hn (1/(n+1)) (by positivity)
  have ht : Tendsto (fun n => d (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hm n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,htx,he⟩ := h u a hv ht
  obtain ⟨n,hp,heq,hq,hr⟩ := ((htx.eventually hu).and he).exists
  obtain ⟨hz,he,hno⟩ := hx n (x n) hp heq hq
  exact hno (hr hz he)

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] [DecidableEq I]

theorem expose_one (H : X → I → ℝ) (q : X → ℝ) (hh : ContDiffAt ℝ 2 H 0)
    (hz : H 0 = 0) (hi : Function.Injective (fderiv ℝ H 0)) (hq : ContDiffAt ℝ 2 q 0)
    (d : Y → I → ℝ) (legal target : Y → ℝ → Prop) (hn : ∀ y a, legal y a → 0 ≤ a)
    (hr : converges H d q legal target) :
    ∃ v : I → ℝ, ∀ᶠ m : ℝ in atTop, ∀ y a, legal y a →
      q 0 + sqerr v/m ≤ a + m*biased m v (d y) ∧
      (q 0 + sqerr v/m = a + m*biased m v (d y) →
        target y a ∧ a = q 0 ∧ d y = 0) := by
  obtain ⟨v,K,hk,hv⟩ := minorant H q hh hz hi hq
  obtain ⟨δ,hδ,hl⟩ := uniform hr _ hv
  refine ⟨v,?_⟩
  filter_upwards [eventually_gt_atTop K,eventually_gt_atTop (1 + (q 0 + sqerr v)/δ^2),
    eventually_gt_atTop 1] with m hm hg hp y a ha
  rw [expansion (hk.trans_lt hm)]
  by_cases hd : ‖d y‖ < δ
  · obtain ⟨x,⟨hu,he⟩,hx,hq',ht⟩ := hl y a ha hd
    rw [hx] at he
    by_cases h0 : d y = 0
    · have hx0 := hu (hx.trans h0)
      rw [hx0] at hq'
      rw [h0]
      simp only [sqerr,dotProduct_zero,mul_zero,sub_zero,zero_add]
      exact ⟨by linarith,fun eq => ⟨ht hx0 (by linarith), by linarith,trivial⟩⟩
    have hs := mul_lt_mul_of_pos_right hm
      ((sq_pos_of_pos (norm_pos_iff.mpr h0)).trans_le (sqbound (d y)))
    exact ⟨by linarith,fun h => by exfalso; linarith⟩
  · have ht : q 0 + sqerr v < (m-1)*δ^2 :=
      (div_lt_iff₀ (by positivity : 0 < δ^2)).mp (by linarith)
    have hle := (pow_le_pow_left₀ hδ.le (le_of_not_gt hd) 2).trans (sqbound (d y))
    have hh' := ht.trans_le (mul_le_mul_of_nonneg_left hle (by linarith))
    have hc := cauchy v (d y)
    have ha' := hn y a ha
    exact ⟨by linarith,fun h => by exfalso; linarith⟩

end OSG.Exposure
