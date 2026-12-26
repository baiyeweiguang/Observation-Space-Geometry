import OSGFull.RefRankAugment
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {K P : Type} [Fintype K] [Fintype P]

def augmentedAt (s : Scene K P) (i : K) := augmented (fun a => sight s a i)

theorem generic_augmented (i : K) (hP : Fintype.card P ≤ 2) :
    Generic (fun s : Scene K P => ∃ r, Surjective (augmentedAt s i r).mulVec) := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (show Fintype.card P ≤ Fintype.card (Fin 2) by simpa)
  let r : PairData P := fun a => bias (e a.1,a.2)
  let p : Layout K P := (fun _ => 0,sample ∘ e)
  let s : Scene K P := (0,p)
  have he : (fun a => sight s a i) = sample ∘ e := by
    funext a
    simp [s,sight_zero,rays,p]
  have hh : Surjective (augmentedAt s i r).mulVec := by
    unfold augmentedAt
    rw [he]
    exact rows_of_sample e
  have hn (a : P) : sight s a i 2 ≠ 0 := by
    have hx : sight s a i = sample (e a) := congrFun he a
    rw [hx]
    generalize e a = b
    fin_cases b <;> norm_num [sample,Matrix.cons_val_two]
  have hr := augmented_rat (q := fun y a => sight y a i) (fun a => sight_rat s a i) hn r
  apply hr.maximal.mono
  intro y hy
  refine ⟨r,(surjective_iff_rank _).mpr ?_⟩
  exact le_antisymm (Matrix.rank_le_card_height _)
    (((surjective_iff_rank _).mp hh).symm.trans_le hy)

theorem generic_side {I : Type} [Fintype I] [Nonempty I] {f : I → K}
    (hf : Injective f) (hI : 2 ≤ Fintype.card I) (hP : Fintype.card P ≤ 2) :
    Generic (fun s : Scene K P => Surjective (side f (orientation s) (sight s)).mulVec) := by
  obtain ⟨C,X,hd,he⟩ := feature_exists (I := I) (P := P)
  let p : Layout K P := (C ∘ invFun f,X)
  let s : Scene K P := (0,p)
  have hn (a : P) (k : K) : sight s a k 2 ≠ 0 := by
    rw [show s = (0,p) from rfl,sight_zero]
    exact hd a (invFun f k)
  have hz : side f (orientation s) (sight s) = parallel C X := by
    rw [show s = (0,p) from rfl,orientation_zero,sight_zero]
    ext a i
    simp only [side,rays,block,parallel,identityRot,p,Matrix.of_apply,Function.comp_apply,
      id_eq,leftInverse_invFun hf _]
  have hr := side_rat (U := orientation) (z := sight) f (orientation_rat s) (sight_rat s) hn
  apply hr.maximal.mono
  intro y hy
  rw [hz,he,multi_value _ _ hI,min_eq_right (by omega)] at hy
  apply (surjective_iff_rank _).mpr
  apply le_antisymm (Matrix.rank_le_card_height _)
  simpa [Axis,mul_comm] using hy

abbrev Large (K : Type) := {A : Finset K // 2 ≤ A.card}

def Extra (s : Scene K P) :=
  (∀ i, ∃ r, Surjective (augmentedAt s i r).mulVec) ∧
    ∀ A : Large K, Surjective (side (fun i : A.1 => i.val) (orientation s) (sight s)).mulVec

theorem generic_extra (hP : Fintype.card P ≤ 2) : Generic (Extra (K := K) (P := P)) := by
  classical
  refine Generic.and (simultaneous fun i => generic_augmented i hP)
    (simultaneous (S := fun A : Large K => fun s : Scene K P =>
      Surjective (side (fun i : A.1 => i.val) (orientation s) (sight s)).mulVec) ?_)
  intro A
  have hI : 2 ≤ Fintype.card ↥A.1 := by simpa using A.2
  letI := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↥A.1 by omega)
  exact generic_side Subtype.val_injective hI hP

end OSG.RefRank
