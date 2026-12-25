import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linearized elimination, arbitrary two-block composition, observability.
All spaces in the inner-product arguments are finite-dimensional real spaces.
The inputs here are linear maps, not a claim that every Jacobian is regular. -/
noncomputable section
namespace ObsGeom
open LinearMap Module
open scoped RealInnerProductSpace

section Algebra
variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- A block of independent new conditions when old rows vanish on new columns. -/
theorem block_onto {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (old : X →ₗ[ℝ] A) (other : X →ₗ[ℝ] B)
    (fresh : Y →ₗ[ℝ] B) (ho : Function.Surjective old) (hn : Function.Surjective fresh) :
    Function.Surjective (fun p : X × Y => (old p.1, other p.1 + fresh p.2)) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := ho a
  obtain ⟨y, hy⟩ := hn (b - other x)
  exact ⟨(x,y), Prod.ext hx (by simp [hy])⟩

/-- The full visibility count expressed without truncated subtraction. -/
theorem full_count (a b : ℕ) :
    (1 + 2*a + b*(3+2*a)) + (6*(a+3)+3*(b+4)) =
      2*(a+3)*(b+4)+7 := by ring

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- A,B send local image covectors to the SAME global state dual. -/
theorem glue_balance (A : X →ₗ[ℝ] Z) (B : Y →ₗ[ℝ] Z) (x : X) (y : Y) :
    (x,y) ∈ ker (A.coprod B) ↔ A x = -B y := by
  rw [mem_ker, coprod_apply]
  exact add_eq_zero_iff_eq_neg

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
/-- Every shared load gives a cross-block normal with that partial load. -/
theorem glue_lift (A : X →ₗ[ℝ] Z) (B : Y →ₗ[ℝ] Z) (z : Z) :
    z ∈ range A ⊓ range B ↔ ∃ x y, (x,y) ∈ ker (A.coprod B) ∧ A x = z := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨x, -y, (glue_balance A B _ _).mpr (by simp [hx, hy]), hx⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨⟨x,rfl⟩, ⟨-y, by rw [map_neg, ← (glue_balance A B x y).mp h]⟩⟩

omit [FiniteDimensional ℝ Z] in
/-- Exact gluing law, even in rank-deficient configurations. -/
theorem glue_dimension (A : X →ₗ[ℝ] Z) (B : Y →ₗ[ℝ] Z) :
    finrank ℝ (ker (A.coprod B)) =
    finrank ℝ (ker A) + finrank ℝ (ker B) +
      finrank ℝ (range A ⊓ range B : Submodule ℝ Z) := by
  have ht := (A.coprod B).finrank_range_add_finrank_ker
  rw [range_coprod, finrank_prod] at ht
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (range A) (range B)
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- No genericity is needed for the rank-completeness equivalence. -/
theorem complete_iff (J : X →ₗ[ℝ] Y) (N : Y →ₗ[ℝ] Z)
    (h : ∀ x, N (J x) = 0) :
    range J = ker N ↔ finrank ℝ (range J) + finrank ℝ (range N) = finrank ℝ Y := by
  have sub : range J ≤ ker N := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hn := N.finrank_range_add_finrank_ker
  constructor
  · intro e
    rw [e, add_comm, hn]
  · intro e
    exact Submodule.eq_of_le_of_finrank_eq sub (by omega)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- Number of spurious tangent directions admitted by incomplete constraints. -/
theorem missing_dimension (J : X →ₗ[ℝ] Y) (N : Y →ₗ[ℝ] Z)
    (h : ∀ x, N (J x) = 0) :
    finrank ℝ (ker N) - finrank ℝ (range J) + finrank ℝ (range J) +
      finrank ℝ (range N) = finrank ℝ Y := by
  have sub : range J ≤ ker N := by
    rintro _ ⟨x,rfl⟩
    exact h x
  rw [Nat.sub_add_cancel (Submodule.finrank_mono sub), add_comm,
    N.finrank_range_add_finrank_ker]

omit [FiniteDimensional ℝ Y] in
/-- Extra nullity beyond a specified subspace of gauge motions. -/
theorem gauge_count (J : X →ₗ[ℝ] Y) (G : Submodule ℝ X) (hg : G ≤ ker J) :
    finrank ℝ (ker J) - finrank ℝ G + finrank ℝ G + finrank ℝ (range J) =
      finrank ℝ X := by
  rw [Nat.sub_add_cancel (Submodule.finrank_mono hg), add_comm,
    J.finrank_range_add_finrank_ker]

omit [FiniteDimensional ℝ Y] in
theorem no_extra_iff (J : X →ₗ[ℝ] Y) (G : Submodule ℝ X) (hg : G ≤ ker J) :
    finrank ℝ (ker J) - finrank ℝ G = 0 ↔ ker J = G := by
  constructor
  · intro h
    have := Submodule.finrank_mono hg
    exact (Submodule.eq_of_le_of_finrank_eq hg (by omega)).symm
  · intro h
    rw [h, Nat.sub_self]
end Algebra

section Inner
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem normal_space (D : X →ₗ[ℝ] Z) : (range D)ᗮ = ker (adjoint D) := by
  ext z
  rw [Submodule.mem_orthogonal', mem_ker]
  constructor
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [adjoint_inner_left]
    exact h _ ⟨_, rfl⟩
  · intro h y hy
    obtain ⟨x,rfl⟩ := hy
    rw [← adjoint_inner_left, h, inner_zero_left]

theorem normal_count (J : X →ₗ[ℝ] Y) :
    finrank ℝ (range J) + finrank ℝ (ker (adjoint J)) = finrank ℝ Y := by
  rw [← normal_space]
  exact (range J).finrank_add_finrank_orthogonal

/-- Exact first-order elimination, without any full-rank assumption. -/
theorem eliminate (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (v : Y) :
    (∃ s, D s + U v = 0) ↔ ∀ l, adjoint D l = 0 → ⟪adjoint U l, v⟫ = 0 := by
  constructor
  · rintro ⟨s,hs⟩ l hl
    have hu : U v = -D s := add_eq_zero_iff_eq_neg'.mp hs
    rw [adjoint_inner_left, hu, inner_neg_right, ← adjoint_inner_left, hl,
      inner_zero_left, neg_zero]
  · intro h
    have hv : U v ∈ (range D)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro l hl
      rw [normal_space] at hl
      rw [← adjoint_inner_left]
      exact h l hl
    rw [Submodule.orthogonal_orthogonal] at hv
    obtain ⟨s,hs⟩ := hv
    exact ⟨-s, by rw [map_neg, hs, neg_add_cancel]⟩

/-- Rank 11 in 12 equations turns elimination into a single scalar test. -/
theorem eliminate_one (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (v : Y)
    (hd : finrank ℝ (range D) + 1 = finrank ℝ Z) (l : Z)
    (hl : adjoint D l = 0) (hne : l ≠ 0) :
    (∃ s, D s + U v = 0) ↔ ⟪adjoint U l, v⟫ = 0 := by
  have sub : Submodule.span ℝ {l} ≤ ker (adjoint D) :=
    Submodule.span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst x; exact hl)
  have hg : Submodule.span ℝ {l} = ker (adjoint D) := by
    apply Submodule.eq_of_le_of_finrank_eq sub
    rw [finrank_span_singleton hne]
    have := normal_count D
    omega
  rw [eliminate]
  constructor
  · exact fun h => h l hl
  · intro h k hk
    have : k ∈ Submodule.span ℝ {l} := hg.symm ▸ (show k ∈ ker (adjoint D) from hk)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp this
    rw [map_smul, real_inner_smul_left, h, mul_zero]
end Inner
end ObsGeom
