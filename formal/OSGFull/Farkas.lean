import ObsGeom.BalancedWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Archimedean
open Finset
noncomputable section
namespace OSG.Poly
variable {I : Type} [Fintype I]

def elim (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] (I × I → ℝ) where
  toFun y p := if u p.1 = 0 then y p.1 else if 0 < u p.1 ∧ u p.2 < 0
    then y p.1/u p.1 - y p.2/u p.2 else 0
  map_add' y z := by funext p; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c y := by funext p; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split_ifs <;> ring

omit [Fintype I] in
theorem kill (u : I → ℝ) : elim u u = 0 := by
  funext p
  simp only [elim,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  split_ifs with h k
  · exact h
  · rw [div_self h,div_self k.2.ne,sub_self]
  · rfl

omit [Fintype I] in
theorem positive (u y : I → ℝ) (hy : 0 ≤ y) : 0 ≤ elim u y := by
  intro p
  simp only [elim,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  split_ifs with h k
  · exact hy _
  · exact sub_nonneg.mpr ((div_nonpos_of_nonneg_of_nonpos (hy _) k.2.le).trans
      (div_nonneg (hy _) k.1.le))
  · exact le_rfl

theorem recover (u y : I → ℝ) (h : 0 ≤ elim u y) : ∃ t : ℝ, 0 ≤ t • u + y := by
  classical
  let b := fun i => -y i / u i
  let L := univ.filter fun i => 0 < u i
  have inter : ∃ t, (∀ i, 0 < u i → b i ≤ t) ∧ ∀ j, u j < 0 → t ≤ b j := by
    by_cases hl : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image b hl
      have hp := (mem_filter.mp hm).2
      refine ⟨b m,fun i hi => hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩),fun j hj => ?_⟩
      have hv : 0 ≤ y m / u m - y j / u j := by
        simpa [elim,hp.ne',hp,hj] using h (m,j)
      simp only [b,neg_div]
      exact neg_le_neg (sub_nonneg.mp hv)
    · obtain ⟨t,ht⟩ := (Set.finite_range b).bddBelow
      refine ⟨t,fun i hi => ?_,fun j _ => ht ⟨j,rfl⟩⟩
      exact (hl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim
  obtain ⟨t,ha,hb⟩ := inter
  refine ⟨t,fun i => ?_⟩
  change 0 ≤ t*u i+y i
  rcases lt_trichotomy (u i) 0 with hi|hi|hi
  · linarith [(le_div_iff_of_neg hi).mp (show t ≤ -y i/u i from hb i hi)]
  · simpa [hi] using (show 0 ≤ y i by simpa [elim,hi] using h (i,i))
  · linarith [(div_le_iff₀ hi).mp (show -y i/u i ≤ t from ha i hi)]

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem separate (s : Finset X) (A : X →ₗ[ℝ] (I → ℝ)) (b : I → ℝ)
    (h : ¬∃ x ∈ Submodule.span ℝ (s : Set X), b ≤ A x) :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, (∀ y, 0 ≤ y → 0 ≤ f y) ∧ 0 < f b ∧
      ∀ x ∈ Submodule.span ℝ (s : Set X), f (A x) = 0 := by
  classical
  induction s using Finset.induction_on generalizing I with
  | empty =>
    have hn : ¬∀ i, b i ≤ 0 := fun hh => h ⟨0,Submodule.zero_mem _,by rw [map_zero];exact hh⟩
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨LinearMap.proj i,fun y hy => hy i,hi,fun x hx => by simp at hx;simp [hx]⟩
  | @insert z s _ ih =>
    let T := elim (A z)
    have hn : ¬∃ x ∈ Submodule.span ℝ (s : Set X), T b ≤ T.comp A x := by
      rintro ⟨x,hx,he⟩
      obtain ⟨t,ht⟩ := recover (A z) (A x - b) (by rw [map_sub];exact sub_nonneg.mpr he)
      apply h
      refine ⟨t • z + x,?_,?_⟩
      · rw [coe_insert]
        exact Submodule.mem_span_insert.mpr ⟨t,x,hx,rfl⟩
      · rw [map_add,map_smul,← sub_nonneg,add_sub_assoc]
        exact ht
    obtain ⟨f,hf,hb,hx⟩ := ih (T.comp A) (T b) hn
    refine ⟨f.comp T,fun y hy => hf _ (positive _ _ hy),hb,?_⟩
    rw [coe_insert]
    intro x hu
    obtain ⟨a,v,hv,rfl⟩ := Submodule.mem_span_insert.mp hu
    simp only [map_add,map_smul,LinearMap.comp_apply,T,kill,map_zero,smul_zero,zero_add]
    exact hx v hv

theorem alternative [Module.Finite ℝ X] (A : X →ₗ[ℝ] (I → ℝ)) (b : I → ℝ)
    (h : ¬∃ x, b ≤ A x) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ 0 < ∑ i, w i*b i ∧ ∀ x, ∑ i, w i*A x i = 0 := by
  classical
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := ℝ) (M := X))
  obtain ⟨f,hp,hb,ha⟩ := separate s A b (by simpa [hs] using h)
  let w := fun i => f (Pi.single i 1)
  have he (y : I → ℝ) : ∑ i, w i * y i = f y := by
    have hd : ∑ i, y i • (Pi.single i 1 : I → ℝ) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => rhs; rw [← hd,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨w,fun i => hp _ (fun j => by simp [Pi.single_apply];split <;> norm_num),
    by rwa [he],fun x => ?_⟩
  rw [he]
  exact ha x (by simp [hs])
end OSG.Poly
