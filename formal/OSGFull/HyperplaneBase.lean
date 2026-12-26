import Mathlib.Analysis.Normed.Module.FiniteDimension
open Module
noncomputable section
namespace OSG.Hyperplane
variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def slice (U : Submodule ℝ V) (x : Form V) : Submodule ℝ V :=
  U ⊓ LinearMap.ker x.toLinearMap

def slices (U : I → Submodule ℝ V) (x : Form V) : Submodule ℝ V :=
  ⨆ i, slice (U i) x

def group (U : I → Submodule ℝ V) (f : I → I) (j : I) : Submodule ℝ V :=
  ⨆ i : {i // f i = j}, U i.val

def price [Fintype I] (U : I → Submodule ℝ V) (f : I → I) : ℕ :=
  ∑ j, (finrank ℝ (group U f j) - 1)

theorem le_group (U : I → Submodule ℝ V) (f : I → I) (i : I) :
    U i ≤ group U f (f i) :=
  le_iSup (fun j : {j // f j = f i} => U j.val) ⟨i,rfl⟩

theorem le_slices (U : I → Submodule ℝ V) (x : Form V) (i : I) :
    slice (U i) x ≤ slices U x := le_iSup (fun j => slice (U j) x) i

theorem slices_group_le (U : I → Submodule ℝ V) (x : Form V) (f : I → I) :
    slices U x ≤ slices (group U f) x :=
  iSup_le fun i => le_trans (inf_le_inf_right _ (le_group U f i)) (le_slices _ _ (f i))

end OSG.Hyperplane
