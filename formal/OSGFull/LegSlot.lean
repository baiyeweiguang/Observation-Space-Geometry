import OSGFull.LegInverse
noncomputable section
open OSG.Flow Filter Set Matrix
open scoped Topology
namespace OSG.Leg
variable {n : Type} [Fintype n] [DecidableEq n]
variable {S : X n → ℝ} {K : Set (X n)} {p x : X n} {g : X n → X n}

def slot (S : X n → ℝ) (K : Set (X n)) (p : X n) :=
  sSup ((fun x => -tilt S p x) '' K)

omit [DecidableEq n] in
theorem maximum (hg : ∀ q, g q ∈ K ∧ IsMinOn (tilt S q) K (g q)) :
    slot S K = fun q => -(S (g q) + q ⬝ᵥ g q) := by
  funext q
  apply IsGreatest.csSup_eq
  refine ⟨⟨g q,(hg q).1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact neg_le_neg (isMinOn_iff.mp (hg q).2 _ hx)

theorem envelope (h : Regular S K) (hg : ∀ q, g q ∈ K ∧ IsMinOn (tilt S q) K (g q))
    (hi : g p ∈ interior K) :
    DifferentiableAt ℝ (slot S K) p ∧ row (slot S K) p = -g p := by
  have hd := (inverse h hg hi).1
  have he := (((h.diff _ (hg p).1).hasFDerivAt.comp p hd.hasFDerivAt).fun_add
    (pair.hasFDerivAt.clm_apply hd.hasFDerivAt)).neg
  rw [maximum hg]
  refine ⟨he.differentiableAt,?_⟩
  funext i
  let d : X n := Pi.single i 1
  change (fderiv ℝ (-(fun q => S (g q)+q ⬝ᵥ g q)) p) d = _
  change HasFDerivAt (-(fun q => S (g q)+q ⬝ᵥ g q)) _ p at he
  rw [he.fderiv]
  change -(fderiv ℝ S (g p) (fderiv ℝ g p d) + (p ⬝ᵥ (fderiv ℝ g p d) + d ⬝ᵥ g p)) = -(g p i)
  rw [← row_dot,station h hi (hg p).2,neg_dotProduct,dotProduct_comm d,dotProduct_single_one]
  ring

theorem curvature (h : Regular S K) (hg : ∀ q, g q ∈ K ∧ IsMinOn (tilt S q) K (g q))
    (hi : g p ∈ interior K) :
    DifferentiableAt ℝ (row (slot S K)) p ∧ J (row (slot S K)) p = (J (row S) (g p))⁻¹ := by
  obtain ⟨hd,he⟩ := inverse h hg hi
  have eq : row (slot S K) =ᶠ[𝓝 p] -g := by
    filter_upwards [hd.continuousAt.eventually (isOpen_interior.mem_nhds hi)] with q hq
    exact (envelope h hg hq).2
  have hf : DifferentiableAt ℝ (row (slot S K)) p := hd.neg.congr_of_eventuallyEq eq
  refine ⟨hf, Matrix.mulVec_injective ?_⟩
  funext d
  rw [applied_J _ _ _ hf,eq.fderiv_eq,hd.hasFDerivAt.neg.fderiv]
  change -(fderiv ℝ g p d) = _
  rw [he,neg_neg]

theorem at_interior (h : Regular S K) (hx : x ∈ interior K) (hm : IsMinOn (tilt S p) K x) :
    DifferentiableAt ℝ (slot S K) p ∧ row (slot S K) p = -x ∧
    DifferentiableAt ℝ (row (slot S K)) p ∧ J (row (slot S K)) p = (J (row S) x)⁻¹ := by
  obtain ⟨g,hg⟩ := minimizers h ⟨x,interior_subset hx⟩
  have he : g p = x := by
    by_contra hn
    exact (unique h hx hm (hg p).1 hn).not_ge (isMinOn_iff.mp (hg p).2 _ (interior_subset hx))
  rw [← he] at hx ⊢
  exact ⟨(envelope h hg hx).1,(envelope h hg hx).2,curvature h hg hx⟩

end OSG.Leg
