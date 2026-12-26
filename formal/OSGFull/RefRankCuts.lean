import OSGFull.RefRankWitness
import OSGFull.RefRankCameras
open Matrix Module ObsGeom Filter Set Function
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K P : Type} [Fintype K] [Fintype P] [DecidableEq P]

/-- Both the parallel subfamily and the full rational rotation chart
    contain every layout with parallel rotations. -/
structure Chart (U : X → K → M3) (q : X → P → K → V3) : Prop where
  rotations : ∀ x k, MatRat x (fun y => U y k)
  vectors : ∀ x a k, VecRat x (fun y => q y a k)
  covers : ∀ p : Layout K P, ∃ x, U x = identityRot K ∧ q x = rays id p

variable {U : X → K → M3} {q : X → P → K → V3}

theorem Chart.regular (h : Chart U q) (hK : 3 ≤ Fintype.card K) :
    Generic (fun x => (∀ a k, q x a k 2 ≠ 0) ∧ (hessian (U x) (q x)).PosDef) := by
  classical
  have ht : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hi⟩ := exists_pair_ne K
  obtain ⟨x,hu,hq⟩ := h.covers (exampleAt i)
  have hd (a : P) (k : K) : q x a k 2 ≠ 0 := by
    rw [hq]
    exact example_depth id i a k
  have he : Injective (stack (U x) (q x)).mulVec := by
    rw [hu,hq]
    exact distinct_example (m := id) (i := i) (j := j) hi
  have hs := stack_rat (U := U) (z := q) (h.rotations x) (h.vectors x) hd
  apply Generic.and
  · exact simultaneous fun a => simultaneous fun k => (h.vectors x a k 2).ne (hd a k)
  · apply hs.maximal.mono
    intro y hy
    apply hessian_pos
    apply (injective_iff_rank _).mpr
    exact le_antisymm (Matrix.rank_le_card_width _) (((injective_iff_rank _).mp he).symm.trans_le hy)

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

theorem Chart.smaller (h : Chart U q) {f : I → K} {g : J → K}
    (hf : Injective f) (hg : Injective g) (hd : ∀ i j, f i ≠ g j)
    (hK : 3 ≤ Fintype.card K) (hl : Fintype.card I ≤ Fintype.card J) :
    Generic (fun x => (crossBlock f g (U x) (q x)).rank =
      cap (Fintype.card I) (Fintype.card P)) := by
  obtain ⟨p,hp,hi,he⟩ := mixed_witness (P := P) hf hg hd hK hl
  obtain ⟨x,hu,hq⟩ := h.covers p
  have hx := cross_rat (U := U) (z := q) f g (h.rotations x) (h.vectors x)
    (by rwa [hq]) (by rwa [hu,hq])
  apply hx.maximal.mono
  intro y hy
  rw [hu,hq,he] at hy
  exact le_antisymm (cross_bound _ _ _ _) hy

theorem Chart.cut [Nonempty J] (h : Chart U q) {f : I → K} {g : J → K}
    (hf : Injective f) (hg : Injective g) (hd : ∀ i j, f i ≠ g j)
    (hK : 3 ≤ Fintype.card K) :
    Generic (fun x => (crossBlock f g (U x) (q x)).rank =
      cap (min (Fintype.card I) (Fintype.card J)) (Fintype.card P)) := by
  rcases le_total (Fintype.card I) (Fintype.card J) with hle | hle
  · rw [min_eq_left hle]
    exact h.smaller hf hg hd hK hle
  · rw [min_eq_right hle]
    exact (h.smaller hg hf (fun j i => (hd i j).symm) hK hle).mono fun y hy =>
      (swap_rank f g _ _).trans hy

variable [DecidableEq K]

abbrev Cut (K : Type) [Fintype K] [DecidableEq K] :=
  {A : Finset K // A.Nonempty ∧ Aᶜ.Nonempty}

def Optimal (R : K → M3) (z : P → K → V3) (A : Cut K) : Prop :=
  (crossBlock (fun i : A.1 => i.val) (fun j : ↥(A.1ᶜ) => j.val) R z).rank =
    cap (min A.1.card A.1ᶜ.card) (Fintype.card P)

def Exact (R : K → M3) (z : P → K → V3) : Prop :=
  (∀ a k, z a k 2 ≠ 0) ∧ (hessian R z).PosDef ∧ ∀ A : Cut K, Optimal R z A

theorem Chart.all_cuts (h : Chart U q) (hK : 3 ≤ Fintype.card K) :
    Generic (fun x => Exact (U x) (q x)) := by
  have ha (A : Cut K) : Generic (fun x => Optimal (U x) (q x) A) := by
    letI : Nonempty ↥A.1 := A.2.1.to_subtype
    letI : Nonempty ↥(A.1ᶜ) := A.2.2.to_subtype
    have hd (i : A.1) (j : ↥(A.1ᶜ)) : (i.val : K) ≠ j.val :=
      fun he => (Finset.mem_compl.mp j.property) (he ▸ i.property)
    have ht := h.cut Subtype.val_injective Subtype.val_injective hd hK
    simpa only [Optimal,Fintype.card_coe] using ht
  have hb := simultaneous (S := fun A x => Optimal (U x) (q x) A) ha
  exact ((h.regular hK).and hb).mono fun _ hh => ⟨hh.1.1,hh.1.2,hh.2⟩

end OSG.RefRank
