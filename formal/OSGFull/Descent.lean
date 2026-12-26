import OSGPath.Finite
noncomputable section
open Set Filter Topology
namespace OSG.FiniteStep
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A tangent projection is a minimum on the whole linear image. -/
def Fit (r g : V) (L : Submodule ℝ V) : Prop :=
  g ∈ L ∧ ∀ w ∈ L, ‖r + g‖ ^ 2 ≤ ‖r + w‖ ^ 2

theorem fit_inner (r g : V) (L : Submodule ℝ V) (h : Fit r g L) :
    inner ℝ r g = -‖g‖^2 := by
  by_cases hg : g = 0
  · simp [hg]
  have hp : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  let a := inner ℝ r g + ‖g‖^2
  have hs (t : ℝ) : 0 ≤ 2*t*a + t^2*‖g‖^2 := by
    have H := h.2 _ (L.smul_mem (1+t) h.1)
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs] at H
    dsimp [a]
    linarith
  have e := hs (-a/‖g‖^2)
  field_simp at e
  exact eq_neg_of_add_eq_zero_left (show a = 0 by nlinarith [sq_nonneg a])

theorem projected_interval (r g : V) (L : Submodule ℝ V)
    (trial : ℝ → V) (K t₀ : ℝ)
    (hp : Fit r g L) (hg : g ≠ 0) (h₀ : t₀ ≤ 1)
    (he : ∀ t ∈ Ioc (0:ℝ) t₀, ‖trial t - (r+t • g)‖ ≤ K*t^2) :
    ∀ t ∈ Ioc (0:ℝ) t₀, t < 2*‖g‖^2/(‖g‖^2+2*K*‖r‖) →
      ‖trial t‖^2 < ‖r‖^2 := by
  intro t ht h
  have hk := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (he t ht)) (pow_pos ht.1 2)
  simpa only [add_sub_cancel] using
    interval r g (fun u => trial u - (r+u • g)) K t₀ hg (fit_inner r g L hp) hk h₀ he t ht h

theorem contraction (r g u : V) (L : Submodule ℝ V) (γ η b : ℝ)
    (hp : Fit r g L) (hγ : 0 ≤ γ) (hc : γ < 1)
    (hd : ‖u - (r+g)‖ ≤ γ * (‖r‖-‖r+g‖))
    (hl : η*(‖r‖^2-b) ≤ ‖g‖^2) :
    ‖u‖^2-b ≤ (1-(1-γ)*η)*(‖r‖^2-b) := by
  have h0 : 0 ≤ 1-γ := by linarith
  have h1 : ‖r+g‖^2 = ‖r‖^2 - ‖g‖^2 := by
    rw [norm_add_sq_real,fit_inner r g L hp]
    ring
  have h2 : ‖u‖ ≤ γ*‖r‖+(1-γ)*‖r+g‖ := by
    linarith [norm_sub_norm_le u (r+g)]
  have h3 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h2)).mpr h2
  have h4 := mul_nonneg (mul_nonneg hγ h0) (sq_nonneg (‖r‖ - ‖r+g‖))
  linarith only [h3,h4,mul_le_mul_of_nonneg_left hl h0,congrArg (fun t => (1-γ)*t) h1]

variable {X : Type} [TopologicalSpace X]
def cost (r : X → V) (x : X) := ‖r x‖^2

theorem sublevel (r : X → V) (D : Set X) (E₀ γ η : ℝ) (s : ℕ → X)
    (g : X → V) (L : X → Submodule ℝ V) (z : X)
    (hγ : 0 ≤ γ) (hc : γ < 1) (hη : 0 < η) (he : η ≤ 1)
    (hr : ContinuousOn r D)
    (hK : IsCompact {x ∈ D | cost r x ≤ E₀})
    (hz : z ∈ D) (hz0 : cost r z ≤ E₀)
    (hmin : ∀ x ∈ D, cost r x ≤ E₀ → cost r z ≤ cost r x)
    (hs : s 0 ∈ D) (h0 : cost r (s 0) ≤ E₀)
    (hstep : ∀ i, s i ∈ D → cost r (s i) ≤ E₀ →
      (cost r z = cost r (s i) ∧ s (i+1) = s i) ∨
      (s (i+1) ∈ D ∧ Fit (r (s i)) (g (s i)) (L (s i)) ∧
       ‖r (s (i+1)) - (r (s i) + g (s i))‖ ≤ γ*(‖r (s i)‖-‖r (s i)+g (s i)‖) ∧
       η*(cost r (s i)-cost r z) ≤ ‖g (s i)‖^2)) :
    (∀ i, s i ∈ D ∧ cost r (s i) ≤ E₀ ∧
        cost r (s i)-cost r z ≤ (1-(1-γ)*η)^i*(cost r (s 0)-cost r z)) ∧
    Tendsto (cost r ∘ s) atTop (𝓝 (cost r z)) ∧
    ((∀ x ∈ D, cost r x = cost r z → x = z) → Tendsto s atTop (𝓝 z)) := by
  let a := 1-(1-γ)*η
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  have hb : a < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hc) hη)
  let K := {x ∈ D | cost r x ≤ E₀}
  have hbase : z ∈ K := ⟨hz,hz0⟩
  have hi (i : ℕ) : s i ∈ D ∧ cost r (s i) ≤ E₀ ∧
      cost r (s i)-cost r z ≤ a^i*(cost r (s 0)-cost r z) := by
    induction i with
    | zero => exact ⟨hs,h0,by simp⟩
    | succ i ih =>
      obtain ⟨hd,hu,hi⟩ := ih
      obtain ⟨hn,hh⟩ : s (i+1) ∈ D ∧
          cost r (s (i+1))-cost r z ≤ a*(cost r (s i)-cost r z) := by
        rcases hstep i hd hu with ⟨heq,hfix⟩ | ⟨hn,hfit,ht,hg⟩
        · exact ⟨hfix.symm ▸ hd,by rw [hfix,heq,sub_self,mul_zero]⟩
        · exact ⟨hn,contraction _ _ _ _ _ _ _ hfit hγ hc ht hg⟩
      refine ⟨hn,?_,?_⟩
      · have hm := hmin (s i) hd hu
        nlinarith
      · rw [pow_succ',mul_assoc]
        exact hh.trans (mul_le_mul_of_nonneg_left hi ha)
  refine ⟨hi,?_⟩
  have hcst : Tendsto (cost r ∘ s) atTop (𝓝 (cost r z)) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const
      (cost r (s 0)-cost r z) |>.add_const (cost r z)
    rw [zero_mul,zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => hmin _ (hi i).1 (hi i).2.1) (fun i => sub_le_iff_le_add.mp (hi i).2.2)
  refine ⟨hcst,fun uniq => ?_⟩
  apply tendsto_def.mpr
  intro U hu
  obtain ⟨W,hw,ho,hzW⟩ := mem_nhds_iff.mp hu
  by_cases hn : (K ∩ Wᶜ).Nonempty
  · have hcont : ContinuousOn (cost r) (K ∩ Wᶜ) :=
      (hr.norm.pow 2).mono (fun _ h => h.1.1)
    obtain ⟨x,hx,hxMin⟩ := (hK.inter_right ho.isClosed_compl).exists_isMinOn hn hcont
    have hxgt : cost r z < cost r x := by
      apply lt_of_le_of_ne (hmin x hx.1.1 hx.1.2)
      intro heq
      exact hx.2 ((uniq x hx.1.1 heq.symm).symm ▸ hzW)
    filter_upwards [hcst.eventually (gt_mem_nhds hxgt)] with i hit
    apply hw
    by_contra h
    exact (not_lt_of_ge (hxMin (show s i ∈ K ∩ Wᶜ from ⟨⟨(hi i).1,(hi i).2.1⟩,h⟩))) hit
  · apply Eventually.of_forall
    intro i
    apply hw
    by_contra h
    exact hn ⟨s i,⟨(hi i).1,(hi i).2.1⟩,h⟩
end OSG.FiniteStep
