import OSGFull.ObserverPivots
import OSGFull.HyperplaneGeneric
open Module Set OSG.Hyperplane
open scoped Topology
noncomputable section
namespace OSG.Masks
variable {K I : Type} [Fintype K]

omit [Fintype K] in
theorem separate {a b : K} (h : a ≠ b) :
    ∃ T : Set (Center K), IsOpen T ∧ Dense T ∧ ∀ x ∈ T, x a ≠ x b := by
  classical
  refine ⟨{x | x a ≠ x b},isOpen_ne_fun (continuous_apply _) (continuous_apply _),
    dense_iff_inter_open.mpr ?_,fun _ hx => hx⟩
  rintro U ho ⟨x,hx⟩
  by_cases he : x a = x b
  · let z : Center K := fun k _ => if k = a then 1 else 0
    have hc : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • z ∈ U :=
      (hc.continuousAt (x := 0)).continuousWithinAt.eventually
        (ho.mem_nhds (by simpa using hx))
    obtain ⟨t,ht,ht'⟩ := (hu.and self_mem_nhdsWithin).exists
    refine ⟨_,ht,?_⟩
    intro hn
    have hc' := congrFun hn 0
    have h₀ : 0 < t := ht'
    simp [z,h.symm,he,h₀.ne'] at hc'
  · exact ⟨x,hx,he⟩

theorem distinct :
    ∃ T : Set (Center K), IsOpen T ∧ Dense T ∧ ∀ x ∈ T, Function.Injective x := by
  classical
  obtain ⟨T,ho,hd,he⟩ := simultaneous
    (fun i : {i : K × K // i.1 ≠ i.2} => fun x : Center K => x i.val.1 ≠ x i.val.2)
    (fun i => separate i.property)
  exact ⟨T,ho,hd,fun x hx a b h => by_contra fun hn => he x hx ⟨(a,b),hn⟩ h⟩

theorem dense_pull {U : Set (Form (Cov K))} (hd : Dense U) : Dense (evaluation ⁻¹' U) := by
  rw [dense_iff_inter_open]
  intro W hw hW
  obtain ⟨_,⟨x,hx,rfl⟩,hu⟩ := dense_iff_inter_open.mp hd (evaluation '' W)
    (evaluation.isOpenMap W hw) (hW.image _)
  exact ⟨x,hx,hu⟩

theorem translation [Fintype I] (S : I → Set K) (hS : ∀ i, (S i).Nontrivial) :
    ∃ Ω : Set (Center K), IsOpen Ω ∧ Dense Ω ∧ ∀ x ∈ Ω,
      Function.Injective x ∧ (∃ b : I → Cov K, ∀ i, pivot (S i) x (b i)) ∧
      ∀ b : I → Cov K, (∀ i, pivot (S i) x (b i)) →
        IsLeast (range (tariff S)) (finrank ℝ (matrixRows S x b)) := by
  obtain ⟨T,ho,hd,he⟩ := distinct (K := K)
  obtain ⟨U,ho',hd',hu⟩ := Hyperplane.generic (fun i => displacements (S i)) (fun i => nonzero (hS i))
  refine ⟨T ∩ evaluation ⁻¹' U,ho.inter (ho'.preimage evaluation.continuous),
    hd.inter_of_isOpen_left (dense_pull hd') ho,?_⟩
  intro x hx
  have hi := he x hx.1
  refine ⟨hi,Classical.axiomOfChoice (fun i => exists_pivot (hS i) hi),fun b hb => ?_⟩
  rw [stacked S x b hb,← graph_price]
  exact hu _ hx.2
end OSG.Masks
