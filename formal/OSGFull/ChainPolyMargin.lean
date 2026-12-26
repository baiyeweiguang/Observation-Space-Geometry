import OSGFull.ChainPolyMin
import OSGFull.ChainPolyGrowth
open Finset Filter
open scoped Topology
noncomputable section
namespace OSG.ChainPoly
variable {ι Z : Type} {T : ℕ} [Fintype ι]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def penalty (a : Plan ι Z T) (i : Fin T) (x y : V ι) :=
  rad (a.1 i.castSucc) x + rad (a.1 i.succ) y
def modified (L : Stage ι Z T) (a : Plan ι Z T) (δ : ℝ) : Stage ι Z T :=
  fun i x y z => L i x y z - δ * penalty a i x y
def loss (a w : Plan ι Z T) :=
  ∑ i : Fin T, penalty a i (w.1 i.castSucc) (w.1 i.succ)

omit [NormedSpace ℝ Z] in
theorem rad_bound (a w : Plan ι Z T) (i : Node T) :
    rad (a.1 i) (w.1 i) ≤ (Fintype.card ι : ℝ) * ‖w-a‖^2 := by
  rw [← nsmul_eq_mul,← card_univ]
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  have h := (norm_le_pi_norm ((w-a).1 i) j).trans
    ((norm_le_pi_norm (w-a).1 i).trans (norm_fst_le (w-a)))
  rw [Real.norm_eq_abs] at h
  exact (sq_le_sq.mpr (h.trans (le_abs_self _)))

omit [NormedSpace ℝ Z] in
theorem loss_bound (a w : Plan ι Z T) :
    loss a w ≤ ((T:ℝ) * (2 * (Fintype.card ι:ℝ))) * ‖w-a‖^2 := by
  have h (i : Fin T) : penalty a i (w.1 i.castSucc) (w.1 i.succ) ≤
      2 * (Fintype.card ι:ℝ) * ‖w-a‖^2 := by
    rw [penalty]
    linarith [rad_bound a w i.castSucc,rad_bound a w i.succ]
  have he := sum_le_card_nsmul univ _ _ (fun i _ => h i)
  simpa only [loss,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using he

omit [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem modified_cost (L : Stage ι Z T) (a w : Plan ι Z T) (δ : ℝ) :
    cost (modified L a δ) w = cost L w - δ * loss a w := by
  simp only [cost,entry,modified,loss,sum_sub_distrib,mul_sum]

variable [ProperSpace Z]
theorem margin (K : Node T → Set (V ι)) (S : Fin T → Set Z)
    (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
    (L : Stage ι Z T) (a : Plan ι Z T) (ha : domain K S ∈ 𝓝 a)
    (hm : ∀ w ∈ domain K S, w ≠ a → cost L a < cost L w)
    (hc : ∀ i, ContinuousOn (fun w => entry L w i) (domain K S))
    (hs : ∀ i, ContDiffAt ℝ 2 (fun w => entry L w i) a)
    (hp : ∀ v ≠ 0, 0 < second (cost L) a v v) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧
      (∀ w ∈ domain K S, cost L a + e * ‖w-a‖^2 ≤ cost (modified L a δ) w) ∧
      (∀ i, ContinuousOn (pref K S (modified L a δ) i) (K i)) ∧
      ((∀ i, i ≠ 0 → i ≠ Fin.last T → ContDiffAt ℝ 2 (pref K S (modified L a δ) i) (a.1 i)) →
        0 < T → ∃ P : Node T → Poly ι, P 0 = 0 ∧ P (Fin.last T) = 0 ∧
          dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S)) := by
  have hD : IsCompact (domain K S) :=
    (isCompact_pi_infinite hK).prod (isCompact_pi_infinite hS)
  have hc' : ContinuousOn (cost L) (domain K S) := continuousOn_finset_sum _ fun i _ => hc i
  have hs' : ContDiffAt ℝ 2 (cost L) a := ContDiffAt.sum fun i _ => hs i
  obtain ⟨d,hd,hd'⟩ := growth _ hD _ a ha hc' hm hs' hp
  let B := (T:ℝ) * (2 * (Fintype.card ι:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  let δ := (d/2)/(B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδB : δ*B ≤ d/2 := by
    have h : δ * (B+1) = d/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlow (w) (hw : w ∈ domain K S) :
      cost L a + d/2 * ‖w-a‖^2 ≤ cost (modified L a δ) w := by
    rw [modified_cost]
    have h : δ * loss a w ≤ d/2 * ‖w-a‖^2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (loss_bound a w) hδ.le)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδB (sq_nonneg _)
    linarith [hd' w hw]
  have hm' (w) (hw : w ∈ domain K S) : cost L a ≤ cost (modified L a δ) w :=
    (le_add_of_nonneg_right (by positivity)).trans (hlow w hw)
  have hg (i) : ContinuousOn (fun w => entry (modified L a δ) w i) (domain K S) := by
    apply (hc i).sub
    apply Continuous.continuousOn
    unfold penalty rad
    fun_prop
  refine ⟨δ,hδ,d/2,by positivity,hlow,pref_continuous K S _ hK hS hg a (mem_of_mem_nhds ha),
    fun hreg hT => ?_⟩
  apply prefix_certificate K S (modified L a δ) hK hS hg a (mem_of_mem_nhds ha) L hT δ hδ
    _ hm' hreg
  intro i x hx y hy z hz
  simp [modified,penalty]

end OSG.ChainPoly
