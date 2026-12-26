import OSGFull.ChainPolyVarMin
import OSGFull.ChainPolyGrowth
open Finset Filter
open scoped Topology
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg second growth)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type} [∀ i, Fintype (ι i)]
variable [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]

def penalty (a : Plan ι Z) (i : Fin T) (x : V (ι i.castSucc)) (y : V (ι i.succ)) :=
  rad (a.1 i.castSucc) x + rad (a.1 i.succ) y
def modified (L : Stage ι Z) (a : Plan ι Z) (δ : ℝ) : Stage ι Z :=
  fun i x y z => L i x y z - δ * penalty a i x y
def loss (a w : Plan ι Z) :=
  ∑ i : Fin T, penalty a i (w.1 i.castSucc) (w.1 i.succ)

omit [∀ j, NormedSpace ℝ (Z j)] in
theorem rad_bound (a w : Plan ι Z) (i : Node T) :
    rad (a.1 i) (w.1 i) ≤ ((∑ j, Fintype.card (ι j)) : ℝ) * ‖w-a‖^2 := by
  have hs : (Fintype.card (ι i) : ℝ) ≤ ∑ j, (Fintype.card (ι j) : ℝ) :=
    single_le_sum (f := fun j => (Fintype.card (ι j) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  rw [← nsmul_eq_mul,← card_univ]
  refine sum_le_card_nsmul _ _ _ fun j _ => ?_
  have h := (norm_le_pi_norm ((w-a).1 i) j).trans
    ((norm_le_pi_norm (w-a).1 i).trans (norm_fst_le (w-a)))
  rw [Real.norm_eq_abs] at h
  exact (sq_le_sq.mpr (h.trans (le_abs_self _)))

omit [∀ j, NormedSpace ℝ (Z j)] in
theorem loss_bound (a w : Plan ι Z) :
    loss a w ≤ ((T:ℝ) * (2 * ((∑ j, Fintype.card (ι j)):ℝ))) * ‖w-a‖^2 := by
  have h (i : Fin T) : penalty a i (w.1 i.castSucc) (w.1 i.succ) ≤
      2 * ((∑ j, Fintype.card (ι j)):ℝ) * ‖w-a‖^2 := by
    rw [penalty]
    linarith [rad_bound a w i.castSucc,rad_bound a w i.succ]
  have he := sum_le_card_nsmul univ _ _ (fun i _ => h i)
  simpa only [loss,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using he

omit [∀ j, NormedSpace ℝ (Z j)] [∀ j, NormedAddCommGroup (Z j)] in
theorem modified_cost (L : Stage ι Z) (a w : Plan ι Z) (δ : ℝ) :
    cost (modified L a δ) w = cost L w - δ * loss a w := by
  simp only [cost,entry,modified,loss,sum_sub_distrib,mul_sum]

variable [∀ j, ProperSpace (Z j)]
theorem margin (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
    (L : Stage ι Z) (a : Plan ι Z) (ha : domain K S ∈ 𝓝 a)
    (hm : ∀ w ∈ domain K S, w ≠ a → cost L a < cost L w)
    (hc : ∀ i, ContinuousOn (fun w => entry L w i) (domain K S))
    (hs : ∀ i, ContDiffAt ℝ 2 (fun w => entry L w i) a)
    (hp : ∀ v ≠ 0, 0 < second (cost L) a v v) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℝ, 0 < e ∧
      (∀ w ∈ domain K S, cost L a + e * ‖w-a‖^2 ≤ cost (modified L a δ) w) ∧
      (∀ i, ContinuousOn (pref K S (modified L a δ) i) (K i)) ∧
      ((∀ i, i ≠ 0 → i ≠ Fin.last T → ContDiffAt ℝ 2 (pref K S (modified L a δ) i) (a.1 i)) →
        0 < T → ∃ P : ∀ i, Poly (ι i), P 0 = 0 ∧ P (Fin.last T) = 0 ∧
          dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S)) := by
  have hD : IsCompact (domain K S) :=
    (isCompact_pi_infinite hK).prod (isCompact_pi_infinite hS)
  have hc' : ContinuousOn (cost L) (domain K S) := continuousOn_finset_sum _ fun i _ => hc i
  have hs' : ContDiffAt ℝ 2 (cost L) a := ContDiffAt.sum fun i _ => hs i
  obtain ⟨d,hd,hd'⟩ := growth _ hD _ a ha hc' hm hs' hp
  let B := (T:ℝ) * (2 * ((∑ j, Fintype.card (ι j)):ℝ))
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

end OSG.ChainPolyVar
