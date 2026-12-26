import OSGFull.ExposureCopies
import ObsGeom.BoundaryMinimal
noncomputable section
open Matrix Filter Set ObsGeom OSG.Contact
open scoped Topology
namespace OSG.Exposure
variable {I X S Z A : Type} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Coordinates of one copy. The chart is needed only at the target.
    R relates a boundary to a change of gauge, including the identity. -/
structure Test (I X S Z : Type) [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (R : S → S → Prop) (s : S) where
  fit : S → Z → Prop
  obs : S → Z → I → ℝ
  ref : Z
  valid : fit s ref
  zero : obs s ref = 0
  opened : ∀ z, IsOpen {u | fit u z}
  continuous : ∀ z u, fit u z → ContinuousAt (fun w => obs w z) u
  readout : X → S
  base : readout 0 = s
  smooth : ContDiffAt ℝ 2 readout 0
  H : X → I → ℝ
  centered : H 0 = 0
  regular : ContDiffAt ℝ 2 H 0
  immersive : Function.Injective (fderiv ℝ H 0)
  gauge : ∀ (u : ℕ → S) (z : ℕ → Z), (∀ i, fit (u i) (z i)) →
    Tendsto (fun i => obs (u i) (z i)) atTop (𝓝 0) →
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      H (x i) = obs (u i) (z i) ∧ R (u i) (readout (x i))

variable {R : S → S → Prop} {s : S} (P : Test I X S Z R s)
def preserved (R : S → S → Prop) (G : S → A → ℝ → Prop) :=
  ∀ u w, R u w → ∀ z a, G u z a → ∃ z', G w z' a

def Test.block (n : ℕ) (v : I → ℝ) (u : S) (z : Fin n → Z) (a : ℝ) :=
  (∀ i, P.fit u (z i)) ∧ a = ∑ i, biased n v (P.obs u (z i))

theorem continuous_biased (m : ℝ) (v : I → ℝ) : Continuous (biased m v) := by
  unfold biased sqerr dotProduct
  fun_prop

theorem Test.strict (n : ℕ) (v : I → ℝ) (b : ℝ) :
    IsOpen (boSub (P.block n v) b) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨z,a,⟨hz,rfl⟩,hb⟩
  have h : ∀ᶠ w in 𝓝 u, ∀ i, P.fit w (z i) :=
    eventually_all.mpr fun i => (P.opened (z i)).mem_nhds (hz i)
  have hc : ContinuousAt (fun w => ∑ i, biased n v (P.obs w (z i))) u :=
    tendsto_finset_sum _ fun i _ =>
      (continuous_biased n v).continuousAt.comp (P.continuous (z i) u (hz i))
  filter_upwards [h,hc.eventually (gt_mem_nhds hb)] with w hw he
  exact ⟨z,_,⟨hw,rfl⟩,he⟩

theorem Test.focus (U : Set S) (ho : IsOpen U) (hs : s ∈ U) (b : ℝ) :
    ∃ n : ℕ, ∀ u ∈ boSub (P.block n 0) b, ∃ w ∈ U, R u w := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ u z, P.fit u z → ‖P.obs u z‖ < δ →
      ∃ w ∈ U, R u w := by
    by_contra! hn
    choose u z hf he hg using fun n : ℕ => hn (1/(n+1)) (by positivity)
    obtain ⟨x,hx,hr⟩ := P.gauge u z hf
      (squeeze_zero_norm (fun i => (he i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hu : ∀ᶠ i in atTop, P.readout (x i) ∈ U :=
      (P.smooth.continuousAt.tendsto.comp hx).eventually (ho.mem_nhds (by rwa [P.base]))
    obtain ⟨i,hi,_,hr'⟩ := (hu.and hr).exists
    exact hg i _ hi hr'
  obtain ⟨δ,hδ,hl⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (b/δ^2)
  refine ⟨m,?_⟩
  rintro u ⟨z,a,⟨hf,rfl⟩,hb⟩
  have near : ∃ i, ‖P.obs u (z i)‖ < δ := by
    by_contra! hn
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (pow_le_pow_left₀ hδ.le (hn i) 2).trans (sqbound (P.obs u (z i)))
    simp [biased] at hb
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact (not_lt_of_ge hsum) (hb.trans ((div_lt_iff₀ (by positivity)).mp hm))
  obtain ⟨i,hi⟩ := near
  exact hl u (z i) (hf i) hi

end OSG.Exposure
