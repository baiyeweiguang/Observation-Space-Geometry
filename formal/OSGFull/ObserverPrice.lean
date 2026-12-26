import OSGFull.ObserverComponents
import OSGFull.HyperplaneBase
open Module Set OSG.Hyperplane
noncomputable section
namespace OSG.Masks
variable {K I : Type} [Fintype K]
abbrev Cov (K : Type) [Fintype K] := Center K →L[ℝ] ℝ

def cov : Row K ≃ₗ[ℝ] Cov K := LinearMap.toContinuousLinearMap

def evaluation : Center K ≃L[ℝ] Form (Cov K) :=
  (((Module.evalEquiv ℝ (Center K)).trans cov.symm.dualMap).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem pairing (x : Center K) (l : Cov K) : evaluation x l = l x := rfl

def displacements (S : Set K) := (rows S).map cov.toLinearMap

theorem nonzero {U : Set K} (h : U.Nontrivial) : displacements U ≠ ⊥ := by
  intro he
  apply rows_ne h
  apply le_bot_iff.mp
  intro x hx
  have hm : cov x ∈ displacements U := ⟨x,hx,rfl⟩
  rw [he,Submodule.mem_bot] at hm
  exact cov.injective (by rw [hm,map_zero])

variable (S : I → Set K)

omit [Fintype K] in
def fiber (f : I → I) (j : I) := fun i : {i // f i = j} => S i.val

omit [Fintype K] in
def tariff [Fintype I] (f : I → I) :=
  ∑ j, (3*(vertexCount (fiber S f j) - componentCount (fiber S f j)) - 1)

theorem group_eq (f : I → I) (j : I) :
    group (displacements ∘ S) f j = (total (fiber S f j)).map cov.toLinearMap := by
  rw [total,Submodule.map_iSup]
  rfl

theorem graph_price [Fintype I] :
    price (displacements ∘ S) = tariff S := by
  funext f
  apply Finset.sum_congr rfl
  intro j _
  rw [group_eq,← incident_rank]
  exact congrArg (· - 1) (LinearEquiv.finrank_eq
    (cov.submoduleMap (total (fiber S f j)))).symm

end OSG.Masks
