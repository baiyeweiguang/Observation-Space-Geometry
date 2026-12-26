import OSGFull.CostManyScan
import OSGFull.CostManySolve
import OSGFull.CostManyChecks
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany
variable {I : Type} [Fintype I] [DecidableEq I]

def atRows (s : Finset I) := checked s (witness (fun i : s => i.val))

theorem atRows_run (s : Finset I) (hs : s.card ≤ 3) :
    Run (inputs I) (atRows s) (138 * Fintype.card I + 39172) := by
  let j := fun i : s => i.val
  let E := extend (inputs I) centroid
  have hc : Fintype.card s ≤ 3 := by rwa [Fintype.card_coe]
  have h : inputs I ⊆ extend E (witness j) := keep (keep (Set.Subset.refl _))
  have ht := checked_run s h (witness j) (saved E _)
  have hp := Run.save (witness j) (witness_expr j hc) ht
  exact (Run.save centroid centroid_expr hp).pad (by omega)

def result (a : Data I) := atRows (chosen univ.toList a) a

theorem arithmetic :
    Run (inputs I) result (859 * Fintype.card I + 39172) := by
  have h := scan_run (univ : Finset I).toList atRows _ atRows_run
  exact h.pad (by rw [length_toList,card_univ];omega)

theorem linear (hk : 3 ≤ Fintype.card I) :
    Run (inputs I) result (14000 * Fintype.card I) :=
  arithmetic.pad (by omega)

end OSG.CostMany
