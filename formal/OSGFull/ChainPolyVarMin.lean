import OSGFull.ChainPolyVarPrefix
open Finset MvPolynomial
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type} [∀ i, Fintype (ι i)] [∀ j, MetricSpace (Z j)]
variable (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j)) (G : Stage ι Z)
variable (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
variable (hc : ∀ i, ContinuousOn (fun w => entry G w i) (domain K S))
variable (a : Plan ι Z) (ha : a ∈ domain K S)

theorem replace_dist (w : Plan ι Z) (i : Node T) (y : V (ι i)) :
    dist (replace w i y) w ≤ dist y (w.1 i) := by
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨(dist_pi_le_iff dist_nonneg).mpr (fun j => ?_),?_⟩
  · by_cases h : j = i
    · subst j; simp [replace]
    · simp [replace,h]
  · simp [replace]

include hK hS hc ha
theorem pref_continuous (i : Node T) : ContinuousOn (pref K S G i) (K i) := by
  have hD : IsCompact (domain K S) :=
    (isCompact_pi_infinite hK).prod (isCompact_pi_infinite hS)
  have hu := hD.uniformContinuousOn_of_continuous (before_continuous K S G hc i)
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hp := prefix_min K S G hK hS hc a ha i
  have hg (x : V (ι i)) (hx : x ∈ K i) (y : V (ι i)) (hy : y ∈ K i) (hxy : dist y x < δ) :
      pref K S G i y - pref K S G i x < ε := by
    obtain ⟨w,hw,he⟩ := (hp x hx).1
    have hv := replace_mem K S w hw.1 i y hy
    have hu' := replace_dist w i y
    rw [show w.1 i = x from hw.2] at hu'
    have hb := hh _ hv.1 _ hw.1 (lt_of_le_of_lt hu' hxy)
    rw [Real.dist_eq,he] at hb
    exact lt_of_le_of_lt (sub_le_sub ((hp y hy).2 (Set.mem_image_of_mem _ hv)) le_rfl)
      (abs_lt.mp hb).2
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have h := hg x hx y hy (by rwa [dist_comm])
  exact ⟨by linarith,hg y hy x hx hxy⟩

def prices : Prices ι :=
  fun i => if i=0 ∨ i=Fin.last T then 0 else pref K S G i

theorem prefix_certificate (L : Stage ι Z) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ)
    (hg : ∀ i : Fin T, ∀ x ∈ K i.castSucc, ∀ y ∈ K i.succ, ∀ z ∈ S i,
      G i x y z + δ * (rad (a.1 i.castSucc) x + rad (a.1 i.succ) y) ≤ L i x y z)
    (hm : ∀ w ∈ domain K S, cost L a ≤ cost G w)
    (hs : ∀ i, i ≠ 0 → i ≠ Fin.last T → ContDiffAt ℝ 2 (pref K S G i) (a.1 i)) :
    ∃ P : ∀ i, Poly (ι i), P 0 = 0 ∧ P (Fin.last T) = 0 ∧
      dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S) := by
  let d := fun i : Fin T => if i.succ = Fin.last T then cost L a else 0
  have hp := prefix_min K S G hK hS hc a ha
  have hsum : ∑ i, d i = cost L a := by
    have e : (0 : Node T) ≠ Fin.last T := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h := Fin.sum_univ_succ (fun i : Node T => if i = Fin.last T then cost L a else 0)
    simp only [sum_ite_eq',mem_univ,if_true,if_neg e,zero_add] at h
    exact h.symm
  refine certificate K S hK L a ha (prices K S G) (by simp [prices]) (by simp [prices])
    ?_ ?_ δ hδ d hsum ?_
  · intro i; unfold prices; split
    · exact continuousOn_const
    exact pref_continuous K S G hK hS hc a ha i
  · intro i; unfold prices; split
    · exact contDiffAt_const
    · rename_i hn; exact hs i (not_or.mp hn).1 (not_or.mp hn).2
  intro i x hx y hy z hz
  have hx' : prices K S G i.castSucc x = pref K S G i.castSucc x := by
    unfold prices; split
    · rename_i h
      have he := h.resolve_right (Fin.castSucc_ne_last i)
      obtain ⟨w,_,hw⟩ := (hp _ _ hx).1
      rw [← hw,Pi.zero_apply,he,initial]
    rfl
  have hy' : prices K S G i.succ y + d i ≤ pref K S G i.succ y := by
    by_cases e : i.succ = Fin.last T
    · obtain ⟨w,hw,he⟩ := (hp _ _ hy).1
      have heq : before G i.succ w = cost G w := by rw [e,terminal]
      rw [← he,heq]
      simp only [prices,if_pos (Or.inr e),Pi.zero_apply,d,if_pos e,zero_add]
      exact hm w hw.1
    simp [prices,d,e,i.succ_ne_zero]
  rw [shift,hx']
  linarith [bellman K S G hK hS hc a ha i x hx y hy z hz,hg i x hx y hy z hz]

end OSG.ChainPolyVar
