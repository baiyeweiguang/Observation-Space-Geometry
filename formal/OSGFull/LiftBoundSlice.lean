import OSGFull.DimBoundTests
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Sym.Card
open Set Matrix Submodule OSG.DimBound
noncomputable section
namespace OSG.LiftBound

abbrev Coord (r : ℕ) := Sym2 (Fin r)
abbrev Symmetric (r : ℕ) := Coord r → ℝ
abbrev Row (r d : ℕ) := Coord r ⊕ Fin d
abbrev Entry (r d : ℕ) := Row r d × Option (Coord r)
abbrev Code (r d : ℕ) := Entry r d → ℝ
def triangle (r : ℕ) := r*(r+1)/2
def size (r d : ℕ) := (triangle r + d)*(triangle r + 1)
variable {r d : ℕ}

theorem triangle_card (r : ℕ) : Fintype.card (Coord r) = triangle r := by
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm]
  rfl

theorem entry_card (r d : ℕ) : Fintype.card (Entry r d) = size r d := by
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,triangle_card]
  rfl

def mat (x : Symmetric r) : Matrix (Fin r) (Fin r) ℝ := of (fun i j => x s(i,j))

theorem mat_symm (x : Symmetric r) : (mat x).IsSymm :=
  IsSymm.ext fun _ _ => congrArg x Sym2.eq_swap

theorem mat_injective : Function.Injective (@mat r) := by
  intro x y h
  funext k
  induction k using Sym2.inductionOn with
  | _ i j => exact congrArg (fun M => M i j) h

theorem mat_surj (A : Matrix (Fin r) (Fin r) ℝ) (h : A.IsSymm) :
    ∃ x, mat x = A :=
  ⟨Sym2.lift ⟨fun i j => A i j, fun i j => h.apply j i⟩,rfl⟩

/-- Any nonempty affine slice is a fibre of a linear endomorphism,
hence can be specified with at most h scalar equations. -/
theorem slice (S : AffineSubspace ℝ (Symmetric r)) (hs : (S : Set (Symmetric r)).Nonempty) :
    ∃ (L : Symmetric r →ₗ[ℝ] Symmetric r) (a : Symmetric r), ∀ x, x ∈ S ↔ L x = a := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨W,h⟩ := S.direction.exists_isCompl
  refine ⟨h.symm.projection,h.symm.projection a,fun x => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha,vsub_eq_sub,
    ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,h.symm.projection_ker]

def read (c : Code r d) (x : Symmetric r) (j : Row r d) :=
  c (j,none) + ∑ i, c (j,some i) * x i

def out (c : Code r d) (x : Symmetric r) : Space d :=
  fun j => read c x (.inr j)

theorem encode (S : AffineSubspace ℝ (Symmetric r)) (hs : (S : Set (Symmetric r)).Nonempty)
    (f : Symmetric r →ᵃ[ℝ] Space d) :
    ∃ c : Code r d, (∀ x, x ∈ S ↔ ∀ i, read c x (.inl i) = 0) ∧ (∀ x, out c x = f x) := by
  obtain ⟨L,a,h⟩ := slice S hs
  refine ⟨fun q => Sum.elim (fun i => q.2.elim (-(a i)) (LinearMap.toMatrix' L i))
    (fun j => q.2.elim (f 0 j) (LinearMap.toMatrix' f.linear j)) q.1,?_,?_⟩
  · intro x
    change x ∈ S ↔ ∀ i, -a i + (LinearMap.toMatrix' L *ᵥ x) i = 0
    rw [LinearMap.toMatrix'_mulVec,h,funext_iff]
    exact forall_congr' (fun i => by constructor <;> intro e <;> linarith)
  · intro x
    funext j
    change f 0 j + (LinearMap.toMatrix' f.linear *ᵥ x) j = f x j
    have he := f.map_vadd 0 x
    rw [vadd_eq_add,vadd_eq_add,add_zero] at he
    rw [LinearMap.toMatrix'_mulVec,he,Pi.add_apply,add_comm]

def spectrum (S : AffineSubspace ℝ (Symmetric r)) (f : Symmetric r →ᵃ[ℝ] Space d) :
    Set (Space d) := f '' {x | x ∈ S ∧ (mat x).PosSemidef}

def decode (c : Code r d) : Set (Space d) :=
  out c '' {x | (∀ i, read c x (.inl i) = 0) ∧ (mat x).PosSemidef}

theorem represent (S : AffineSubspace ℝ (Symmetric r)) (hs : (S : Set (Symmetric r)).Nonempty)
    (f : Symmetric r →ᵃ[ℝ] Space d) :
    ∃ c : Code r d, decode c = spectrum S f := by
  obtain ⟨c,h,e⟩ := encode S hs f
  exact ⟨c,by simp only [decode,spectrum,funext e,h]⟩

end OSG.LiftBound
