import OSGFull.ProbeTests
open Matrix Module ObsGeom OSG.Pose Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def observedRow (V : M3) (t x : V3) : Slot → ℝ :=
  fun k => ray (pixel (V *ᵥ (x-t))) k.1 * ray (pixel x) k.2

def patch (V : M3) (t : V3) : Set V3 :=
  {x | 0 < x 2 ∧ 0 < (V *ᵥ (x-t)) 2 ∧ t ⨯₃ x ≠ 0}

theorem patch_open (V : M3) (t : V3) : IsOpen (patch V t) := by
  have h : Continuous (fun x : V3 => (V *ᵥ (x-t)) 2) := by
    simp [mulVec,dotProduct,Fin.sum_univ_three]
    fun_prop
  exact (isOpen_lt continuous_const (continuous_apply 2)).inter
    ((isOpen_lt continuous_const h).inter
      (isOpen_ne_fun (Ring.cross_cont continuous_const continuous_id) continuous_const))

theorem observed_eval (V : M3) (t x : V3) (M : M3) :
    observedRow V t x ⬝ᵥ vector M =
      ray (pixel (V *ᵥ (x-t))) ⬝ᵥ M *ᵥ ray (pixel x) := by
  simp only [observedRow,vector,dotProduct,Fintype.sum_prod_type,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem observed_zero (V : M3) (t x : V3) (M : M3) (hx : x ∈ patch V t)
    (h : observedRow V t x ⬝ᵥ vector M = 0) :
    (x-t) ⬝ᵥ (Vᵀ * M) *ᵥ x = 0 := by
  rw [observed_eval,ray_inv hx.2.1,ray_inv hx.1,mulVec_smul,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (inv_ne_zero hx.2.1.ne'))).resolve_left (inv_ne_zero hx.1.ne')
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact he

theorem polynomial_zero (t : V3) (A : M3) {U : Set V3} (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ x ∈ U, (x-t) ⬝ᵥ A *ᵥ x = 0) : ∀ x, (x-t) ⬝ᵥ A *ᵥ x = 0 := by
  let f (x : V3) := (x-t) ⬝ᵥ A *ᵥ x
  have hc : ContDiff ℝ ω f := by
    simp only [f,dotProduct,mulVec,Fin.sum_univ_three,Pi.sub_apply]
    fun_prop
  have ha : AnalyticOnNhd ℝ f Set.univ := fun _ _ => hc.contDiffAt.analyticAt
  obtain ⟨a,ha'⟩ := hu
  have he : f =ᶠ[𝓝 a] 0 := by
    filter_upwards [ho.mem_nhds ha'] with x hx
    exact h x hx
  exact fun x => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ a) he (Set.mem_univ x)

theorem axial_of_vanishing {t : V3} (ht : t ≠ 0) (A : M3)
    (h : ∀ x, (x-t) ⬝ᵥ A *ᵥ x = 0) : ∃ k : ℝ, A = k • skew t := by
  have hq (x : V3) : x ⬝ᵥ A *ᵥ x = 0 ∧ t ⬝ᵥ A *ᵥ x = 0 := by
    have hp := h x
    have hn := h (-x)
    simp only [sub_dotProduct,mulVec_neg,neg_dotProduct,dotProduct_neg] at hp hn
    constructor <;> linarith
  obtain ⟨w,hw⟩ := Shape.axial A (Ring.six_skew A fun x _ => (hq x).1)
  have he : t ⨯₃ w = 0 := by
    funext i
    have hh := (hq (axis3 i)).2
    rw [← hw,spin,triple_product_permutation,triple_product_permutation] at hh
    simpa only [axis3,single_dotProduct,one_mul,Pi.zero_apply] using hh
  have hw' : w = ((t ⬝ᵥ t)⁻¹ * (t ⬝ᵥ w)) • t := by
    have eq := cross_cross_eq_smul_sub_smul' t t w
    rw [he,map_zero] at eq
    rw [← smul_smul,sub_eq_zero.mp eq.symm,inv_smul_smul₀ (dot_nonzero3 _ ht).ne']
  refine ⟨(t ⬝ᵥ t)⁻¹ * (t ⬝ᵥ w),?_⟩
  rw [← hw]
  apply Matrix.mulVec_injective
  funext x
  rw [spin,smul_mulVec,spin]
  conv => lhs; rw [hw',map_smul,LinearMap.smul_apply]

theorem line_from_patch {V : M3} {t : V3} (hv : Proper V) (ht : t ≠ 0)
    {U : Set V3} (ho : IsOpen U) (hu : U.Nonempty) (hs : U ⊆ patch V t)
    (M : M3) (h : ∀ x ∈ U, observedRow V t x ⬝ᵥ vector M = 0) :
    ∃ k : ℝ, M = k • (V * skew t) := by
  have he := polynomial_zero t (Vᵀ * M) ho hu fun x hx =>
    observed_zero V t x M (hs hx) (h x hx)
  obtain ⟨k,hk⟩ := axial_of_vanishing ht _ he
  refine ⟨k,?_⟩
  rw [← Matrix.mul_smul,← hk,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hv.1,Matrix.one_mul]

end OSG.Probe
