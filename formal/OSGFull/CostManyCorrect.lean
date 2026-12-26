import OSGFull.CostManyProgram
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany
variable {I : Type} [Fintype I] [LinearOrder I]

/-- The selected rows, the feasibility decision and the exact point-value pair
are outputs of the same computation. The numerator identity relates the scalar
output to the pairwise formula without charging a quadratic evaluation. -/
def Correct (a : Data I) (o : Out I) : Prop :=
  let s := o.1
  let j := fun i : s => i.val
  let A := selected (axes a) j
  let h := offsets a ∘ j
  let w := weight ∘ a
  let p := point ∘ a
  let x := solve A h (mean w p)
  basis (axes a) j ∧ s.card ≤ 3 ∧ 0 < D A ∧
    (o.2 = none ↔ ¬ ∃ y, physical a y) ∧
    (test a ↔ o.2 = some (x,total a x)) ∧
    (test a → physical a x ∧ D A * total a x = numerator A h w p ∧
      ∀ y, physical a y →
        total a y = total a x + W w * norm2 (y-x) ∧ total a x ≤ total a y ∧
        (total a x = total a y ↔ y=x))

theorem atRows_correct [Nonempty I] (s : Finset I) (a : Data I) (hs : s.card ≤ 3)
    (hb : basis (axes a) (fun i : s => i.val)) :
    Correct a (atRows s a) := by
  let j := fun i : s => i.val
  let x := witness j a
  obtain ⟨hg,_,hh⟩ := conditional a j hb
  have he : residual a x = 0 ↔ test a :=
    (residual_zero a x).trans ⟨fun hx => (criterion a).mpr ⟨x,hx⟩,fun ht => (hh ht).1⟩
  change Correct a (if residual a x = 0 then (s,some (x,eval a x)) else (s,none))
  split
  · rename_i hz
    have ht := he.mp hz
    have hv : eval a x = total a x := (cost_eq a x (hh ht).1).symm
    refine ⟨hb,hs,hg,?_,?_,hh⟩
    · simp only [← criterion,ht,not_true_eq_false,reduceCtorEq]
    · exact ⟨fun _ => congrArg (fun r => some (x,r)) hv,fun _ => ht⟩
  · rename_i hz
    have ht := mt he.mpr hz
    refine ⟨hb,hs,hg,?_,?_,hh⟩
    · exact ⟨fun _ => mt (criterion a).mpr ht,fun _ => rfl⟩
    · exact ⟨fun h => (ht h).elim,by simp⟩

theorem correct [Nonempty I] (a : Data I) : Correct a (result a) :=
  atRows_correct _ a (scan_width _ _) (scan_basis (axes a))

theorem fixed_depth (hk : 3 ≤ Fintype.card I) :
    Run (inputs I) result (14000 * Fintype.card I) ∧
      ∀ a : Data I, Correct a (result a) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  exact ⟨linear hk, correct⟩

end OSG.CostMany
