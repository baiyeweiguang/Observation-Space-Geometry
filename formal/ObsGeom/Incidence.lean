import ObsGeom.Optimization
import ObsGeom.Optimality

/-! Exact (not linearized) elimination of potentials from affine observations,
projection onto unions, and a certificate for a strict quadratic margin. -/
noncomputable section
namespace ObsGeom
open LinearMap
open scoped RealInnerProductSpace
variable {X Y Z I : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

def cycles (D : X →ₗ[ℝ] Z) : Z →ₗ[ℝ] Z :=
  (ker (adjoint D)).starProjection.toLinearMap

theorem potential_iff (D : X →ₗ[ℝ] Z) (z : Z) :
    (∃ x, D x = z) ↔ cycles D z = 0 := by
  change _ ↔ (ker (adjoint D)).starProjection z = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, ← normal_space,
    Submodule.orthogonal_orthogonal, LinearMap.mem_range]

theorem affine_cycles (D : X →ₗ[ℝ] Z) (L : Y →ₗ[ℝ] Z) (b : Z) (u : Y) :
    (∃ x, D x = L u + b) ↔ (cycles D ∘ₗ L) u = -cycles D b := by
  rw [potential_iff, map_add, add_eq_zero_iff_eq_neg, comp_apply]

theorem observation_union (D : X →ₗ[ℝ] Z) (L : I → Y →ₗ[ℝ] Z) (b : I → Z) :
    {u | ∃ i x, D x = L i u + b i} =
    ⋃ i, {u | (cycles D ∘ₗ L i) u = -cycles D (b i)} := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact exists_congr fun i => affine_cycles D (L i) (b i) u

omit [InnerProductSpace ℝ Y] in
/-- No compactness of the parameter set and no attainment of the outer infimum
is assumed. Empty pieces are omitted by indexing only nonempty pieces. -/
theorem best_union (pieces : I → Set Y) (π : I → Y) (y p : Y)
    (hb : ∀ i, Best (pieces i) y (π i)) :
    Best (⋃ i, pieces i) y p ↔
      p ∈ ⋃ i, pieces i ∧ ∀ i, ‖y-p‖^2 ≤ ‖y-π i‖^2 := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i => h _ (Set.mem_iUnion.mpr ⟨i,(hb i).1⟩)
  · intro h q hq
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
    exact (h i).trans ((hb i).2 q hi)

omit [InnerProductSpace ℝ Y] in
theorem best_union_exists (pieces : I → Set Y) (π : I → Y) (y : Y)
    (hb : ∀ i, Best (pieces i) y (π i)) :
    (∃ p, Best (⋃ i, pieces i) y p) ↔
      ∃ i, ∀ j, ‖y-π i‖^2 ≤ ‖y-π j‖^2 := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hi,h⟩ := (best_union pieces π y p hb).mp hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,fun j => ((hb i).2 p hi).trans (h j)⟩
  · rintro ⟨i,h⟩
    exact ⟨π i, (best_union pieces π y (π i) hb).mpr
      ⟨Set.mem_iUnion.mpr ⟨i,(hb i).1⟩,h⟩⟩

/-- A second global membership test on the same observation ray is equivalent
to a uniform quadratic margin at the original data. -/
theorem stretched_best (M : Set Y) (y p : Y) (hp : p ∈ M) (a : ℝ) (ha : a < 1) :
    Best M (p + (1-a)⁻¹ • (y-p)) p ↔
      ∀ q ∈ M, a * ‖q-p‖^2 ≤ ‖y-q‖^2 - ‖y-p‖^2 := by
  rw [best_iff_chords, and_iff_right hp]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  rw [add_sub_cancel_left, real_inner_smul_left, chord_identity,
      mul_left_comm, inv_mul_le_iff₀ (sub_pos.mpr ha)]
  constructor <;> intro h <;> linarith
end ObsGeom
