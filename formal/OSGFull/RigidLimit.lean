import ObsGeom.SixRays
import OSGFull.ShapeRank
open Matrix ObsGeom OSG.Pose
noncomputable section
namespace OSG.Ring
def test (d : V3) := (∃ i, d = axis3 i) ∨ ∃ i j, i ≠ j ∧ d = axis3 i + axis3 j
def aligned (h a b : V3) := b ⬝ᵥ (h ⨯₃ a) = 0 ∧ 0 ≤ (h ⨯₃ a) ⬝ᵥ (h ⨯₃ b)

theorem six_skew (A : M3) (h : ∀ d, test d → d ⬝ᵥ A *ᵥ d = 0) : Aᵀ = -A := by
  have diag (i) : A i i = 0 := by
    simpa only [axis3,mulVec_single_one,single_dotProduct,one_mul,col_apply] using
      h (axis3 i) (.inl ⟨i,rfl⟩)
  ext i j
  change A j i = -A i j
  by_cases hij : i=j
  · simp [hij,diag]
  have eq := h _ (.inr ⟨i,j,hij,rfl⟩)
  simp only [mulVec_add,add_dotProduct,dotProduct_add,axis3,mulVec_single_one,
    single_dotProduct,one_mul,col_apply,diag] at eq
  linarith

theorem collapsed (h u : V3) (hu : h ⬝ᵥ h = 1) (hz : h ⨯₃ u = 0) :
    u = (h ⬝ᵥ u) • h := by
  have he := cross_cross_eq_smul_sub_smul' h h u
  rw [hz,map_zero,hu,one_smul] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem along (R : M3) (h : V3) (hu : h ⬝ᵥ h = 1)
    (ht : ∀ d, test d → aligned h (R *ᵥ d) d) :
    ∃ s : ℝ, ∀ x, h ⨯₃ (R *ᵥ x) = s • (h ⨯₃ x) := by
  let A := skew h * R
  have hs : Aᵀ = -A := six_skew A fun d hd => by
    unfold A;rw [← mulVec_mulVec,spin]
    exact (ht d hd).1
  obtain ⟨w,hw⟩ := Shape.axial A hs
  have hz : h ⨯₃ w = 0 := by
    have hk : Aᵀ *ᵥ h = 0 := by
      unfold A
      rw [transpose_mul,skew_transpose,← mulVec_mulVec,Matrix.neg_mulVec,spin,cross_self,neg_zero,mulVec_zero]
    rw [hs,← hw,Matrix.neg_mulVec,spin,neg_eq_zero] at hk
    rw [← cross_anticomm,hk,neg_zero]
  refine ⟨h ⬝ᵥ w,fun x => ?_⟩
  have e := congrArg (fun M : M3 => M *ᵥ x) hw
  change skew w *ᵥ x = (skew h * R) *ᵥ x at e
  rw [← mulVec_mulVec,spin,spin] at e
  rw [← e]
  conv => lhs; rw [collapsed h w hu hz,map_smul,LinearMap.smul_apply]

theorem unique (R : M3) (hr : Proper R) (h : V3) (hu : h ⬝ᵥ h = 1)
    (ht : ∀ d, test d → aligned h (R *ᵥ d) d) : R = 1 := by
  obtain ⟨s,hs⟩ := along R h hu ht
  have hn : ∃ i, h ⨯₃ axis3 i ≠ 0 := by
    by_contra! he
    have hm : skew h = 0 := by
      ext i j
      have e := he j
      rw [← spin,axis3,mulVec_single_one] at e
      exact congrFun e i
    have e (i j) : skew h i j = 0 := congrFun (congrFun hm i) j
    have hh : h = 0 := by
      funext i
      fin_cases i
      · exact e 2 1
      · exact e 0 2
      · exact e 1 0
    simp [hh] at hu
  obtain ⟨i,hi⟩ := hn
  have hp : 0 < s := by
    have he := (ht _ (.inl ⟨i,rfl⟩)).2
    rw [hs,smul_dotProduct,smul_eq_mul] at he
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left he (dot_nonzero3 _ hi)) ?_
    intro hz
    have hc := hs (Rᵀ *ᵥ axis3 i)
    rw [mulVec_mulVec,Matrix.mul_eq_one_comm.mp hr.1,one_mulVec,← hz,zero_smul] at hc
    exact hi hc
  apply rank_one_rigid hr hp h (fun i => h ⬝ᵥ (R *ᵥ axis3 i - s • axis3 i))
  intro j
  have hd := collapsed h (R *ᵥ axis3 j - s • axis3 j) hu (by rw [map_sub,map_smul,hs,sub_self])
  exact (sub_eq_iff_eq_add'.mp hd)
end OSG.Ring
