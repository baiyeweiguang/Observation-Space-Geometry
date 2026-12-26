import OSGFull.Rays
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
open Matrix ObsGeom Set
noncomputable section
namespace OSG.Harmonics
structure Pose where
  t : V3
  R : M3
  unit : t ⬝ᵥ t = 1
  so : Proper R

abbrev I := Fin 3
abbrev D := Fin 5
abbrev Fn := Pose → ℝ
abbrev TIdx := Unit ⊕ I ⊕ D
abbrev RIdx := Unit ⊕ (I × I) ⊕ (D × D)
def coord (i : I) : Fn := fun z => z.t i
def rot (i a : I) : Fn := fun z => z.R i a
def pair : D → I × I := ![(0,0),(1,1),(0,1),(0,2),(1,2)]
def kr (i j : I) : ℝ := if i = j then 1 else 0

def spherical (i j : I) : Fn := fun z => z.t i * z.t j - kr i j / 3
def harmonic (i j a b : I) : Fn := fun z =>
  (z.R i a * z.R j b + z.R i b * z.R j a)/2 - kr i j * kr a b / 3

def trFeat : TIdx → Fn :=
  Sum.elim (fun _ => 1) (Sum.elim coord (fun p => spherical (pair p).1 (pair p).2))
def roFeat : RIdx → Fn :=
  Sum.elim (fun _ => 1) (Sum.elim (fun p => rot p.1 p.2)
    (fun p => harmonic (pair p.1).1 (pair p.1).2 (pair p.2).1 (pair p.2).2))
def firstT : Option I → Fn := fun i => i.elim 1 coord
def firstR : Option (I × I) → Fn := fun i => i.elim 1 (fun p => rot p.1 p.2)
def space {ι : Type} (φ : ι → Fn) := Submodule.span ℝ (range φ)
def tensor {ι κ : Type} (φ : ι → Fn) (ψ : κ → Fn) (p : ι × κ) := φ p.1 * ψ p.2

theorem basis_mem {ι : Type} (φ : ι → Fn) (i : ι) : φ i ∈ space φ :=
  Submodule.subset_span (mem_range_self i)

theorem bilinear {ι κ : Type} [Fintype ι] [Fintype κ] (φ : ι → Fn) (ψ : κ → Fn)
    (L : Submodule ℝ Fn) (h : ∀ i j, φ i * ψ j ∈ L) {f g : Fn}
    (hf : f ∈ space φ) (hg : g ∈ space ψ) : f*g ∈ L := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hg
  rw [Finset.sum_mul]
  refine L.sum_mem fun i _ => ?_
  rw [Finset.mul_sum]
  refine L.sum_mem fun j _ => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  exact L.smul_mem _ (L.smul_mem _ (h i j))

theorem symmetric_span (L : Submodule ℝ Fn) (H : I → I → Fn)
    (hs : ∀ i j, H i j = H j i) (ht : H 0 0 + H 1 1 + H 2 2 = 0)
    (h : ∀ p, H (pair p).1 (pair p).2 ∈ L) (i j : I) : H i j ∈ L := by
  have h0 : H 0 0 ∈ L := h 0
  have h1 : H 1 1 ∈ L := h 1
  have h2 : H 0 1 ∈ L := h 2
  have h3 : H 0 2 ∈ L := h 3
  have h4 : H 1 2 ∈ L := h 4
  have h5 : H 2 2 ∈ L := by
    rw [eq_neg_of_add_eq_zero_right ht]
    exact L.neg_mem (L.add_mem h0 h1)
  fin_cases i <;> fin_cases j <;> first | assumption | rw [hs]; assumption

theorem spherical_mem (i j : I) : spherical i j ∈ space trFeat := by
  refine symmetric_span _ _ ?_ ?_ (fun p => basis_mem trFeat (.inr (.inr p))) i j
  · intro a b
    funext z
    simp [spherical,kr,eq_comm,mul_comm]
  · funext z
    have hu := z.unit
    simp [dotProduct,Fin.sum_univ_three] at hu
    simp [spherical,kr]
    linarith

theorem harmonic_mem (i j a b : I) : harmonic i j a b ∈ space roFeat := by
  refine symmetric_span _ (fun i j => harmonic i j a b) ?_ ?_ ?_ i j
  · intro u v
    funext z
    simp only [harmonic,show kr u v = kr v u by simp [kr,eq_comm]]
    ring
  · funext z
    have hu : (z.Rᵀ*z.R) a b = kr a b := by rw [z.so.1];simp [kr,Matrix.one_apply]
    simp [Matrix.mul_apply,Fin.sum_univ_three] at hu
    simp [harmonic,show kr 0 0 = 1 from rfl,show kr 1 1 = 1 from rfl,show kr 2 2 = 1 from rfl]
    linarith
  intro p
  refine symmetric_span _ (harmonic (pair p).1 (pair p).2) ?_ ?_
    (fun d => basis_mem roFeat (.inr (.inr (p,d)))) a b
  · intro u v
    funext z
    simp only [harmonic,show kr u v = kr v u by simp [kr,eq_comm]]
    ring
  · funext z
    have hu : (z.R*z.Rᵀ) (pair p).1 (pair p).2 = kr (pair p).1 (pair p).2 := by
      rw [Matrix.mul_eq_one_comm.mp z.so.1];simp [kr,Matrix.one_apply]
    simp [Matrix.mul_apply,Fin.sum_univ_three] at hu
    simp [harmonic,show kr 0 0 = 1 from rfl,show kr 1 1 = 1 from rfl,show kr 2 2 = 1 from rfl]
    linarith

def axis (i : I) : V3 := Pi.single i 1
theorem skew_mem (i j a b : I) :
    rot i a * rot j b - rot i b * rot j a ∈ space roFeat := by
  let u := axis i ⨯₃ axis j
  let v := axis a ⨯₃ axis b
  have eq : rot i a * rot j b - rot i b * rot j a =
      ∑ x, ∑ y, (v x * u y) • rot y x := by
    funext z
    have he := cross_dot_cross (z.Rᵀ *ᵥ axis i) (z.Rᵀ *ᵥ axis j) (axis a) (axis b)
    rw [ro_cross_transport (proper_transpose z.so)] at he
    have h (i a : I) : (z.Rᵀ *ᵥ axis i) ⬝ᵥ axis a = z.R i a := by
      simp [axis,mulVec,dotProduct,Pi.single_apply]
    rw [h,h,h,h] at he
    rw [← show z.R i a * z.R j b - z.R i b * z.R j a =
         (rot i a * rot j b - rot i b * rot j a) z from rfl,← he]
    simp only [u,v,rot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct,mulVec,
      Matrix.transpose_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [eq]
  exact (space roFeat).sum_mem fun x _ => (space roFeat).sum_mem fun y _ =>
    (space roFeat).smul_mem _ (basis_mem roFeat (.inr (.inl (y,x))))

theorem tensor_square {f : Fn} (hf : f ∈ space (tensor firstT firstR)) :
    f^2 ∈ space (tensor trFeat roFeat) := by
  have ht : ∀ i j, firstT i * firstT j ∈ space trFeat := by
    rintro (_|i) (_|j)
    · simp only [show firstT none = 1 from rfl,one_mul];exact basis_mem trFeat (.inl ())
    · rw [show firstT none = 1 from rfl,one_mul];exact basis_mem trFeat (.inr (.inl j))
    · rw [show firstT none = 1 from rfl,mul_one];exact basis_mem trFeat (.inr (.inl i))
    · have he : firstT (some i) * firstT (some j) =
          spherical i j + (kr i j / 3) • trFeat (.inl ()) := by
        funext z
        change z.t i * z.t j = (z.t i * z.t j - kr i j / 3) + (kr i j / 3) * 1
        ring
      rw [he]
      exact (space trFeat).add_mem (spherical_mem i j)
        ((space trFeat).smul_mem _ (basis_mem trFeat _))
  have hr : ∀ i j, firstR i * firstR j ∈ space roFeat := by
    rintro (_|⟨i,a⟩) (_|⟨j,b⟩)
    · rw [show firstR none = 1 from rfl,one_mul];exact basis_mem roFeat (.inl ())
    · rw [show firstR none = 1 from rfl,one_mul];exact basis_mem roFeat (.inr (.inl (j,b)))
    · rw [show firstR none = 1 from rfl,mul_one];exact basis_mem roFeat (.inr (.inl (i,a)))
    · have he : firstR (some (i,a)) * firstR (some (j,b)) =
          harmonic i j a b + (kr i j * kr a b / 3) • roFeat (.inl ()) +
          (1/2 : ℝ) • (rot i a * rot j b - rot i b * rot j a) := by
        funext z
        change z.R i a * z.R j b = harmonic i j a b z + kr i j * kr a b / 3 * 1 +
          1/2*(z.R i a*z.R j b-z.R i b*z.R j a)
        unfold harmonic
        ring
      rw [he]
      exact (space roFeat).add_mem ((space roFeat).add_mem (harmonic_mem i j a b)
        ((space roFeat).smul_mem _ (basis_mem roFeat _))) ((space roFeat).smul_mem _ (skew_mem i j a b))
  rw [sq]
  refine bilinear _ _ _ ?_ hf hf
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [tensor]
  rw [mul_mul_mul_comm]
  exact bilinear trFeat roFeat _ (fun p q => basis_mem (tensor trFeat roFeat) (p,q)) (ht i j) (hr a b)
end OSG.Harmonics
