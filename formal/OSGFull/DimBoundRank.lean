import OSGFull.DimBoundContinuous
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Analysis.Real.Cardinality
open Set Metric Polynomial AlgebraicIndependent
noncomputable section
namespace OSG.DimBound

variable {P d : ℕ}
theorem adjoin_countable (R : Type) [CommRing R] [Algebra R ℝ] [Countable R]
    (s : Set ℝ) (hs : s.Finite) : Countable (Algebra.adjoin R s) := by
  haveI : Countable s := hs.countable.to_subtype
  haveI : Countable (MvPolynomial s R) := by
    unfold MvPolynomial AddMonoidAlgebra;infer_instance
  rw [Algebra.adjoin_eq_range]
  exact Set.countable_coe_iff.mpr (Set.countable_range _)

theorem alg_countable (R : Type) [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
    [Countable R] : {x : ℝ | IsAlgebraic R x}.Countable := by
  classical
  haveI : Countable (AddMonoidAlgebra R ℕ) := by unfold AddMonoidAlgebra;infer_instance
  haveI : Countable R[X] := Polynomial.toFinsupp_injective.countable
  let Z := fun p : R[X] => (↑(p.map (algebraMap R ℝ)).roots.toFinset : Set ℝ)
  have hz : (⋃ p, Z p).Countable := Set.countable_iUnion fun _ => (Finset.finite_toSet _).countable
  apply hz.mono
  rintro x ⟨p,hp,he⟩
  have hn : p.map (algebraMap R ℝ) ≠ 0 := by
    intro hu
    exact hp (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective R ℝ)
      (hu.trans (Polynomial.map_zero _).symm))
  refine Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_)⟩
  rw [Polynomial.IsRoot,Polynomial.eval_map]
  exact he

theorem span_countable (R : Type) [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
    [Countable R] (s : Set ℝ) (hs : s.Finite) :
    ((matroid R ℝ).closure s).Countable := by
  haveI := adjoin_countable R s hs
  rw [matroid_closure_eq]
  exact alg_countable (Algebra.adjoin R s)

/-- Pick independent coordinates one at a time, avoiding the countable
algebraic closure of the previous choices. -/
theorem avoid (M : Matroid ℝ) (hm : M.E = univ)
    (hh : ∀ s : Set ℝ, s.Finite → (M.closure s).Countable)
    (U : Fin P → Set ℝ) (hu : ∀ i, ¬ (U i).Countable) :
    ∃ x : Space P, (∀ i, x i ∈ U i) ∧ Function.Injective x ∧ M.Indep (range x) := by
  induction P with
  | zero =>
    exact ⟨0,fun i => i.elim0,fun i => i.elim0,by rw [range_eq_empty];exact M.empty_indep⟩
  | succ P ih =>
    obtain ⟨x,hx,hi,he⟩ := ih (fun i => U i.succ) (fun i => hu i.succ)
    obtain ⟨a,ha,hn⟩ := Set.not_subset.mp
      (show ¬U 0 ⊆ M.closure (range x) from fun h => hu 0 ((hh _ (finite_range x)).mono h))
    have h₀ : a ∉ range x := fun h => hn (M.subset_closure _ (by rw [hm];exact subset_univ _) h)
    refine ⟨Fin.cons a x,?_,Fin.cons_injective_iff.mpr ⟨h₀,hi⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => exact hx i
    · rw [Fin.range_cons,he.insert_indep_iff]
      exact Or.inl ⟨by rw [hm];trivial,hn⟩

theorem independent_patch (R : Type) [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
    [Countable R] {U : Set (Space P)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ x ∈ U, Function.Injective x ∧ (matroid R ℝ).Indep (range x) := by
  obtain ⟨y,hy⟩ := hu
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho _ hy
  obtain ⟨x,hx,hi,he⟩ := avoid (matroid R ℝ) (matroid_e R ℝ) (span_countable R)
    (fun i => Ioo (y i-r) (y i+r)) (fun i => by rw [Cardinal.Real.Ioo_countable_iff];linarith)
  refine ⟨x,hb ?_,hi,he⟩
  rw [mem_ball,dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(hx i).1,(hx i).2]

theorem rank_bound (R : Type) [CommRing R] [Algebra R ℝ] [FaithfulSMul R ℝ]
    (x : Space P) (hi : Function.Injective x) (he : (matroid R ℝ).Indep (range x))
    (p : Space d) (ha : ∀ i, IsAlgebraic (Algebra.adjoin R (range p)) (x i)) : P ≤ d := by
  let M := matroid R ℝ
  have hs : range x ⊆ M.closure (range p) := by
    unfold M;rw [matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact ha i
  have h : ENat.card (Fin P) ≤ ENat.card (Fin d) := calc
    _ ≤ (range x).encard := hi.encard_range
    _ = M.eRk (range x) := he.eRk_eq_encard.symm
    _ ≤ M.eRk (M.closure (range p)) := M.eRk_mono hs
    _ = M.eRk (range p) := M.eRk_closure_eq _
    _ ≤ (range p).encard := M.eRk_le_encard _
    _ ≤ ENat.card (Fin d) := by rw [← image_univ,← encard_univ]; exact encard_image_le _ _
  simpa only [ENat.card_eq_coe_fintype_card,Fintype.card_fin,Nat.cast_le] using h

end OSG.DimBound
