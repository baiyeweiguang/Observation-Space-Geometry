import OSGFull.ChainPolyVarCoupled
import OSGFull.ChainPolyParam
import OSGFull.ChainPolyVarMargin
open Filter Finset
open scoped Topology
noncomputable section
open OSG.ChainPoly (V Poly rad weighted radius_nonneg second growth smooth_value)
namespace OSG.ChainPolyVar
variable {T : ℕ} {ι : Node T → Type} {Z : Fin T → Type} [∀ i, Fintype (ι i)]
variable [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]

theorem interface_interior (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (a : Plan ι Z) (ha : domain K S ∈ 𝓝 a) (i : Node T) : K i ∈ 𝓝 (a.1 i) := by
  have hr : Continuous (fun z : V (ι i) × Plan ι Z => replace z.2 i z.1) :=
    continuous_iff_continuousAt.mpr fun z => (replace_smooth i z).continuousAt
  have hu : Continuous (fun x : V (ι i) => replace a i x) :=
    hr.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun x : V (ι i) => replace a i x) (𝓝 (a.1 i)) (𝓝 a) := by
    simpa only [show replace a i (a.1 i) = a by simp [replace]] using hu.tendsto (a.1 i)
  have hv := ht.eventually (show ∀ᶠ w in 𝓝 a, w ∈ domain K S from ha)
  filter_upwards [hv] with x hx
  simpa [replace] using hx.1 i

theorem pref_smooth [∀ j, FiniteDimensional ℝ (Z j)] (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (hK : ∀ i, IsCompact (K i)) (hS : ∀ i, IsCompact (S i))
    (G : Stage ι Z) (a : Plan ι Z) (ha : domain K S ∈ 𝓝 a)
    (hc : ∀ j, ContinuousOn (fun w => entry G w j) (domain K S))
    (hs : ∀ j, ContDiffAt ℝ 2 (fun w => entry G w j) a)
    (c : ℝ) (hc' : 0 < c) (hg : ∀ w ∈ domain K S, cost G a + c * ‖w-a‖^2 ≤ cost G w)
    (i : Node T) : ContDiffAt ℝ 2 (pref K S G i) (a.1 i) := by
  have ha' := mem_of_mem_nhds ha
  have hD : IsCompact (domain K S) :=
    (isCompact_pi_infinite hK).prod (isCompact_pi_infinite hS)
  have hmin (w) (hw : w ∈ domain K S) : cost G a ≤ cost G w :=
    (le_add_of_nonneg_right (by positivity)).trans (hg w hw)
  let m := fun x => pref K S G i x + cost G a
  have hm : ContinuousOn m (K i) :=
    (pref_continuous K S G hK hS hc a ha' i).add continuousOn_const
  have hv := smooth_value (K i) (domain K S) (hK i) hD (coupled G i a) m (a.1 i) a
    (interface_interior K S a ha i) ha (coupled_continuous K S G i a ha' hc) hm
    (fun x hx => coupled_min K S G i a ha' hmin x hx
      (prefix_min K S G hK hS hc a ha' i x hx))
    (coupled_smooth G i a hs) (c/2) (by positivity) (coupled_growth K S G i a ha' c hc' hg)
  simpa [m] using hv.sub (contDiffAt_const (c := cost G a))

omit [∀ j, NormedSpace ℝ (Z j)] in
theorem modified_continuous (K : ∀ i, Set (V (ι i))) (S : ∀ j, Set (Z j))
    (L : Stage ι Z) (a : Plan ι Z) (δ : ℝ)
    (hc : ∀ j, ContinuousOn (fun w => entry L w j) (domain K S)) (j : Fin T) :
    ContinuousOn (fun w => entry (modified L a δ) w j) (domain K S) := by
  apply (hc j).sub
  apply Continuous.continuousOn
  unfold penalty rad
  fun_prop

theorem modified_smooth (L : Stage ι Z) (a : Plan ι Z) (δ : ℝ)
    (hs : ∀ j, ContDiffAt ℝ 2 (fun w => entry L w j) a) (j : Fin T) :
    ContDiffAt ℝ 2 (fun w => entry (modified L a δ) w j) a := by
  have hr (i : Node T) : ContDiffAt ℝ 2 (fun w => rad (a.1 i) (w.1 i)) a := by
    have hx : ContDiffAt ℝ 2 Prod.fst a := contDiffAt_fst
    have hi := contDiffAt_pi.mp hx i
    apply ContDiffAt.sum
    intro k _
    exact ((contDiffAt_pi.mp hi k).sub contDiffAt_const).pow 2
  exact (hs j).sub (contDiffAt_const.mul ((hr j.castSucc).add (hr j.succ)))

end OSG.ChainPolyVar
