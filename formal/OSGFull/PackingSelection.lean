import OSGFull.PackingSupport
open ObsGeom Set Metric
noncomputable section
namespace OSG.Packing
variable {q ε G C : ℝ}
def adjust (C : ℝ) (x p : Vec) : Vec := fun i => 2*C*x i-p i

theorem distance (x y p r : Vec)
    (h : ∀ i, |(x i + adjust C x p i)-(y i + adjust C y r i)| ≤ width q ε)
    (hq : 0 < q) (he : 0 < ε) :
    saEval r (x-y) - saEval p (x-y) + 2*C*sq (x-y) ≤ q*ε := by
  have hb := (sp_graph x y (adjust C x p) (adjust C y r)).trans (sp_box _ _ _ _ _ h)
  have ha : saEval (adjust C x p) (x-y) - saEval (adjust C y r) (x-y) =
      saEval r (x-y) - saEval p (x-y) + 2*C*sq (x-y) := by
    unfold saEval adjust sq
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [ha,width,mul_pow,Real.sq_sqrt (by positivity),Fintype.card_fin] at hb
  norm_num at hb
  linarith

theorem reverse (p x y : Vec) : saEval p (y-x) = -saEval p (x-y) ∧ sq (y-x) = sq (x-y) := by
  rw [← neg_sub]
  simp only [saEval,sq,Pi.neg_apply,neg_sq,mul_neg,Finset.sum_neg_distrib,and_self]

theorem select {W Tag : Type} [Fintype Tag] (tag : W → Tag)
    (x p : W → Vec) (F : W → Vec → ℝ) (Q : W → ℝ)
    (hq : 0 < q) (he : 0 < ε) (hg : 0 ≤ G) (hc : 0 ≤ C)
    (hQ : ∀ z, q ≤ Q z) (hx : ∀ z, x z ∈ cube) (hp : ∀ z i, |p z i| ≤ G)
    (hf : ∀ w z, tag z = tag w → F z (x z) ≤ F w (x z))
    (hu : ∀ w z, F w (x z) ≤ F w (x w) + saEval (p w) (x z-x w) + C*sq (x z-x w)) :
    ∃ R : Set W, R.Finite ∧ R.ncard ≤ Fintype.card Tag * count (1+2*C+G) q ε ^ 5 ∧
    ∀ z, ∃ v, IsLeast ((fun w => F w (x z) / Q z) '' {w ∈ R | tag z = tag w}) v ∧
      0 ≤ v - F z (x z)/Q z ∧ v - F z (x z)/Q z ≤ ε := by
  let Z := fun z i => x z i + adjust C (x z) (p z) i
  have hb (z : W) (i : Fin 5) : |Z z i| ≤ 1+2*C+G := by
    have hv : |x z i| ≤ 1 := abs_le.mpr ⟨(hx z).1 i,(hx z).2 i⟩
    have h' : |2*C*x z i| ≤ 2*C := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*C by positivity)]
      exact mul_le_of_le_one_right (by positivity) hv
    unfold Z adjust
    exact (abs_add_le _ _).trans ((add_le_add hv
      ((abs_sub _ _).trans (add_le_add h' (hp z i)))).trans_eq (add_assoc _ _ _).symm)
  obtain ⟨R,hr,hn,hs⟩ := representatives (by positivity : 0 < 1+2*C+G) hq he tag Z hb
  refine ⟨R,hr,hn,fun z => ?_⟩
  obtain ⟨w,hw,ht,hd⟩ := hs z
  have hm := distance (x z) (x w) (p z) (p w) hd hq he
  have hr' := hu z w
  rw [(reverse _ _ _).1,(reverse (p z) _ _).2] at hr'
  have hb' : F w (x z) ≤ F z (x z)+q*ε := by linarith [hu w z,hf z w ht.symm]
  let U := {u ∈ R | tag z = tag u}
  let f := fun u => F u (x z)/Q z
  have hU : U.Finite := hr.subset (fun _ h => h.1)
  obtain ⟨v,hv⟩ := (hU.image f).isCompact.exists_isLeast ⟨f w,w,⟨hw,ht⟩,rfl⟩
  refine ⟨v,hv,sub_nonneg.mpr ?_,?_⟩
  · obtain ⟨u,⟨_,h⟩,rfl⟩ := hv.1
    exact div_le_div_of_nonneg_right (hf u z h) (hq.trans_le (hQ z)).le
  · apply sub_le_iff_le_add'.mpr
    exact (hv.2 (show f w ∈ f '' U from ⟨w,⟨hw,ht⟩,rfl⟩)).trans
      (sp_ratio hq (hQ z) he.le (hf w z ht) hb').2
end OSG.Packing
