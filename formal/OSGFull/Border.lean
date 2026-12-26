import OSGFull.Chart
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OSG.Border
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def gauge (F : X × Z → Z) (e : Z) :=
  ∀ x z t, F (x,z) = 0 → F (x,z + (t:ℝ) • e) = 0

def restricted (A : X × Z →L[ℝ] Z) := A.comp (ContinuousLinearMap.inr ℝ X Z)
def addColumn (A : X × Z →L[ℝ] Z) (p : Z →L[ℝ] ℝ) (w : Z) :=
  A + (p.comp (ContinuousLinearMap.snd ℝ X Z)).smulRight w

omit [FiniteDimensional ℝ Z] in
theorem vertical {F : X × Z → Z} {A : X × Z →L[ℝ] Z} {x : X} {z e : Z}
    (h : gauge F e) (h₀ : F (x,z) = 0) (hd : HasFDerivAt F A (x,z)) :
    restricted A e = 0 := by
  have hl : HasDerivAt (fun t : ℝ => (x,z+t • e)) (0,e) 0 := by
    simpa only [one_smul] using ((hasDerivAt_const (0:ℝ) x).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z))
  have hu := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hu.unique ((hasDerivAt_const (0:ℝ) (0:Z)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => h x z t h₀))

theorem left_kernel (D : Z →L[ℝ] Z)
    (hr : finrank ℝ (LinearMap.range D.toLinearMap) + 1 = finrank ℝ Z) :
    ∃ l : Z →L[ℝ] ℝ, l ≠ 0 ∧ ∀ x, l (D x) = 0 := by
  have hs : LinearMap.range D.toLinearMap < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h,finrank_top] at hr
    omega
  obtain ⟨l,hn,hl⟩ := Submodule.exists_le_ker_of_lt_top _ hs
  exact ⟨l.toContinuousLinearMap,fun h => hn (LinearMap.ext fun z =>
    DFunLike.congr_fun h z),fun x => hl (LinearMap.mem_range_self D.toLinearMap x)⟩

theorem invertible (A : X × Z →L[ℝ] Z) (p : Z →L[ℝ] ℝ) (w e : Z) (l : Z →L[ℝ] ℝ)
    (h : restricted A e = 0) (hp : p e = 1) (hw : l w ≠ 0)
    (hl : ∀ x, l (restricted A x) = 0)
    (hr : finrank ℝ (LinearMap.range (restricted A).toLinearMap) + 1 = finrank ℝ Z) :
    Function.Bijective (restricted (addColumn A p w)) := by
  let D := (restricted A).toLinearMap
  have hn : e ≠ 0 := fun he => by rw [he,map_zero] at hp; exact zero_ne_one hp
  have he : Submodule.span ℝ {e} = LinearMap.ker D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    · rw [finrank_span_singleton hn]
      have hc := D.finrank_range_add_finrank_ker
      change finrank ℝ (LinearMap.range D) + 1 = finrank ℝ Z at hr
      omega
  let B := (restricted (addColumn A p w)).toLinearMap
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change restricted A u + p u • w = 0 at hu
    have hc := congrArg l hu
    rw [map_add,map_smul,hl,map_zero,zero_add,smul_eq_mul] at hc
    have hz := (mul_eq_zero.mp hc).resolve_right hw
    rw [hz,zero_smul,add_zero] at hu
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show u ∈ Submodule.span ℝ {e} from he.symm ▸ (show u ∈ LinearMap.ker D from hu))
    rw [← ha,map_smul,hp,smul_eq_mul,mul_one] at hz
    rw [← ha,hz,zero_smul]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

omit [FiniteDimensional ℝ Z] in
theorem normal_nonzero (A : X × Z →L[ℝ] Z) (l : Z →L[ℝ] ℝ)
    (ha : Function.Surjective A) (hn : l ≠ 0) (hl : ∀ x, l (restricted A x) = 0) :
    ∃ u, l (A (u,0)) ≠ 0 := by
  by_contra! h
  apply hn
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := ha z
  rw [show (x,y) = (x,(0:Z)) + (0,y) by simp,map_add,map_add,h]
  exact (zero_add _).trans (hl y)
end OSG.Border
