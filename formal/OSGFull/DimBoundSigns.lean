import OSGFull.DimBoundContinuous
import Mathlib.Topology.Algebra.Polynomial
open Polynomial Set Filter
open scoped Topology
noncomputable section
namespace OSG.DimBound
variable {d : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Option (Fin d)) ℝ
def eval (p : Poly d) (x : Space d) (z : ℝ) :=
  MvPolynomial.eval (fun i => i.elim z x) p

/-- Semialgebraic relations in d parameters and a scalar output. Atoms are
arbitrary real multivariate polynomials, combined by finite Boolean formulas. -/
inductive Semi : (Space d → ℝ → Prop) → Prop where
  | zero (p : Poly d) : Semi (fun x z => eval p x z = 0)
  | pos (p : Poly d) : Semi (fun x z => 0 < eval p x z)
  | conj {F G} : Semi F → Semi G → Semi (fun x z => F x z ∧ G x z)
  | disj {F G} : Semi F → Semi G → Semi (fun x z => F x z ∨ G x z)
  | neg {F} : Semi F → Semi (fun x z => ¬ F x z)

/-- Gather the finitely many coefficients before specializing the parameters. -/
theorem specialize (p : Poly d) :
    ∃ C : Finset ℝ, ∀ (R : Type) [CommRing R] [Algebra R ℝ],
      (∀ c ∈ C, c ∈ range (algebraMap R ℝ)) →
      ∀ x : Space d, (∀ i, x i ∈ range (algebraMap R ℝ)) →
      ∃ q : R[X], ∀ z : ℝ, eval p x z = aeval z q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{c},fun R _ _ hc x _ => ?_⟩
    obtain ⟨r,hr⟩ := hc c (by simp)
    exact ⟨Polynomial.C r,fun z => by simp [eval,hr]⟩
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨C ∪ D,fun R _ _ hc x hx => ?_⟩
    obtain ⟨u,hu⟩ := hC R (fun c h => hc _ (Finset.mem_union_left _ h)) x hx
    obtain ⟨v,hv⟩ := hD R (fun c h => hc _ (Finset.mem_union_right _ h)) x hx
    refine ⟨u+v,fun z => ?_⟩
    rw [map_add,← hu,← hv]; exact map_add _ _ _
  | mul_X p i hp =>
    obtain ⟨C,hC⟩ := hp
    refine ⟨C,fun R _ _ hc x hx => ?_⟩
    obtain ⟨u,hu⟩ := hC R hc x hx
    cases i with
    | none =>
      refine ⟨u*X,fun z => ?_⟩
      rw [map_mul,← hu,aeval_X]
      simp [eval]
    | some i =>
      obtain ⟨r,hr⟩ := hx i
      refine ⟨u*Polynomial.C r,fun z => ?_⟩
      rw [map_mul,← hu,aeval_C,hr]
      simp [eval]

def Stable (F : Space d → ℝ → Prop) :=
  ∃ C : Finset ℝ, ∀ (R : Type) [CommRing R] [Algebra R ℝ],
    (∀ c ∈ C, c ∈ range (algebraMap R ℝ)) →
    ∀ x : Space d, (∀ i, x i ∈ range (algebraMap R ℝ)) →
    ∀ y : ℝ, Transcendental R y → ∀ᶠ z in 𝓝 y, F x z ↔ F x y

theorem Stable.binary {F G : Space d → ℝ → Prop} (hf : Stable F) (hg : Stable G)
    (op : Prop → Prop → Prop) : Stable (fun x z => op (F x z) (G x z)) := by
  classical
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C ∪ D,fun R _ _ hc x hx y hy => ?_⟩
  filter_upwards [hC R (fun c h => hc _ (Finset.mem_union_left _ h)) x hx y hy,
    hD R (fun c h => hc _ (Finset.mem_union_right _ h)) x hx y hy] with z hz hw
  rw [hz,hw]

theorem Semi.stable {F : Space d → ℝ → Prop} (h : Semi F) : Stable F := by
  induction h with
  | zero p =>
    obtain ⟨C,hC⟩ := specialize p
    refine ⟨C,fun R _ _ hc x hx y hy => ?_⟩
    obtain ⟨q,hq⟩ := hC R hc x hx
    by_cases e : q=0
    · simp [hq,e]
    have hn : aeval y q ≠ 0 := fun h => hy ⟨q,e,h⟩
    have hh : Continuous (fun z : ℝ => aeval z q) := q.continuous_aeval
    filter_upwards [hh.continuousAt.eventually_ne hn] with z hz
    simp [hq,hn,hz]
  | pos p =>
    obtain ⟨C,hC⟩ := specialize p
    refine ⟨C,fun R _ _ hc x hx y hy => ?_⟩
    obtain ⟨q,hq⟩ := hC R hc x hx
    by_cases e : q=0
    · simp [hq,e]
    have hn : aeval y q ≠ 0 := fun h => hy ⟨q,e,h⟩
    have hh : Continuous (fun z : ℝ => aeval z q) := q.continuous_aeval
    rcases lt_or_gt_of_ne hn with h|h
    · filter_upwards [hh.continuousAt.eventually (gt_mem_nhds h)] with z hz
      simp [hq,not_lt.mpr h.le,not_lt.mpr (le_of_lt hz)]
    · filter_upwards [hh.continuousAt.eventually (lt_mem_nhds h)] with z hz
      simp [hq,h,hz]
  | conj _ _ ih jh => exact ih.binary jh And
  | disj _ _ ih jh => exact ih.binary jh Or
  | neg _ ih =>
    obtain ⟨C,hC⟩ := ih
    exact ⟨C,fun R _ _ hc x hx y hy => (hC R hc x hx y hy).mono fun _ he => not_congr he⟩

theorem Semi.isolated {F : Space d → ℝ → Prop} (h : Semi F) :
    ∃ C : Finset ℝ, ∀ (R : Type) [CommRing R] [Algebra R ℝ],
      (∀ c ∈ C, c ∈ range (algebraMap R ℝ)) →
      ∀ x : Space d, (∀ i, x i ∈ range (algebraMap R ℝ)) →
      ∀ y : ℝ, F x y → (∀ z, F x z → z=y) → IsAlgebraic R y := by
  obtain ⟨C,hC⟩ := h.stable
  refine ⟨C,fun R _ _ hc x hx y hy hu => ?_⟩
  by_contra ht
  have he : ∀ᶠ z in 𝓝[>] y, F x z ↔ F x y :=
    (hC R hc x hx y ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hzy⟩ := (he.and (show ∀ᶠ z in 𝓝[>] y, y < z from self_mem_nhdsWithin)).exists
  exact hzy.ne (hu z (hz.mpr hy)).symm

end OSG.DimBound
