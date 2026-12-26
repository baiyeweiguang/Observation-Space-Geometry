import OSGFull.ChainPolyVarSmooth
open Filter Finset
open scoped Topology
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg second growth smooth_value)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type} [∀ i, Fintype (ι i)]
variable [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)] [∀ j, FiniteDimensional ℝ (Z j)]

theorem regular_chain (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
    (L : Stage ι Z) (a : Plan ι Z) (ha : domain K S ∈ 𝓝 a)
    (hm : ∀ w ∈ domain K S, w ≠ a → cost L a < cost L w)
    (hc : ∀ i, ContinuousOn (fun w => entry L w i) (domain K S))
    (hs : ∀ i, ContDiffAt ℝ 2 (fun w => entry L w i) a)
    (hp : ∀ v ≠ 0, 0 < second (cost L) a v v) :
    ∃ P : ∀ i, Poly (ι i), P 0 = 0 ∧ P (Fin.last T) = 0 ∧
      dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S) := by
  by_cases ht : 0 < T
  · obtain ⟨δ,_,e,he,hg,_,hcert⟩ := margin K S hK hS L a ha hm hc hs hp
    have hzero : cost (modified L a δ) a = cost L a := by
      simp [modified_cost,loss,penalty,rad]
    rw [← hzero] at hg
    exact hcert (fun i _ _ => pref_smooth K S hK hS _ a ha
      (modified_continuous K S L a δ hc) (modified_smooth L a δ hs) e he hg i) ht
  have hT : T = 0 := by omega
  subst T
  refine ⟨0,rfl,rfl,by simp [dual,cost],?_⟩
  symm
  refine IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ (mem_of_mem_nhds ha),?_⟩
  rintro _ ⟨w,_,rfl⟩
  simp [cost]

def tupleAt (i : Fin T) (w : Plan ι Z) := (w.1 i.castSucc,w.1 i.succ,w.2 i)
def stageFn (L : Stage ι Z) (i : Fin T) (t : V (ι i.castSucc) × V (ι i.succ) × Z i) := L i t.1 t.2.1 t.2.2

/-- Finite polynomial certificates on a regular chain.  The stages need only be smooth at
the restriction of the minimizer.  No regularity of the optimized prefix values is assumed. -/
theorem finite_polynomial_certificate (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
    (L : Stage ι Z) (a : Plan ι Z) (ha : domain K S ∈ 𝓝 a)
    (hm : ∀ w ∈ domain K S, w ≠ a → cost L a < cost L w)
    (hc : ∀ i, ContinuousOn (stageFn L i) (K i.castSucc ×ˢ K i.succ ×ˢ S i))
    (hs : ∀ i, ContDiffAt ℝ 2 (stageFn L i) (tupleAt i a))
    (hp : ∀ v ≠ 0, 0 < second (cost L) a v v) :
    ∃ P : ∀ i, Poly (ι i), P 0 = 0 ∧ P (Fin.last T) = 0 ∧
      dual K S L (read P) = cost L a ∧ cost L a = sInf (cost L '' domain K S) := by
  refine regular_chain K S hK hS L a ha hm ?_ ?_ hp
  · intro i
    have ht : Continuous (tupleAt (ι := ι) (Z := Z) i) := by unfold tupleAt;fun_prop
    exact (hc i).comp ht.continuousOn fun _ hw => ⟨hw.1 _,hw.1 _,hw.2 _⟩
  · intro i
    have ht : ContDiffAt ℝ 2 (tupleAt i) a := by
      have hx : ContDiffAt ℝ 2 Prod.fst a := contDiffAt_fst
      have hz : ContDiffAt ℝ 2 Prod.snd a := contDiffAt_snd
      exact (contDiffAt_pi.mp hx i.castSucc).prodMk
        ((contDiffAt_pi.mp hx i.succ).prodMk (contDiffAt_pi.mp hz i))
    exact (hs i).comp a ht

end OSG.ChainPolyVar
