import ObsGeom.Linear

/-! Bridge from hidden-variable elimination to image normals.
'linearLift' states the geometric linearization contract, rather than assuming
the desired normal-space identity. -/
noncomputable section
namespace ObsGeom
open LinearMap Module
open scoped RealInnerProductSpace

variable {P X Y Z : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

def imageNormals (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) :=
  (adjoint U).comp (ker (adjoint D)).subtype

theorem normals_exact (J : P →ₗ[ℝ] Y) (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z)
    (linearLift : ∀ v, v ∈ range J ↔ ∃ s, D s + U v = 0) :
    range (imageNormals D U) = (range J)ᗮ := by
  have he : (range (imageNormals D U))ᗮ = range J := by
    ext v
    rw [Submodule.mem_orthogonal, linearLift, eliminate]
    constructor
    · intro h l hl
      exact h _ ⟨⟨l,hl⟩,rfl⟩
    · rintro h _ ⟨l,rfl⟩
      exact h l.val l.property
  exact (Submodule.orthogonal_orthogonal _).symm.trans (congrArg Submodule.orthogonal he)

theorem normals_injective (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z)
    (onto : ∀ z, ∃ s v, D s + U v = z) :
    Function.Injective (imageNormals D U) := by
  apply ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro l hl
  have hd : adjoint D l.val = 0 := l.property
  have hu : adjoint U l.val = 0 := hl
  obtain ⟨s,v,h⟩ := onto l.val
  change l = 0
  apply Subtype.ext
  change l.val = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    _ = ⟪l.val, D s + U v⟫ := by rw [h]
    _ = 0 := by rw [inner_add_right, ← adjoint_inner_left, ← adjoint_inner_left,
                    hd, hu, inner_zero_left, inner_zero_left, add_zero]

theorem hidden_count (J : P →ₗ[ℝ] Y) (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z)
    (linearLift : ∀ v, v ∈ range J ↔ ∃ s, D s + U v = 0)
    (onto : ∀ z, ∃ s v, D s + U v = z) :
    finrank ℝ (range J) + finrank ℝ Z = finrank ℝ Y + finrank ℝ (range D) := by
  have h := (LinearEquiv.ofInjective (imageNormals D U) (normals_injective D U onto)).finrank_eq
  rw [normals_exact J D U linearLift] at h
  have hn := (range J).finrank_add_finrank_orthogonal
  have hd := normal_count D
  omega

/-- A 12-equation / 24-image-coordinate lift with hidden rank 11. -/
theorem tile_rank (J : P →ₗ[ℝ] Y) (D : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z)
    (linearLift : ∀ v, v ∈ range J ↔ ∃ s, D s + U v = 0)
    (onto : ∀ z, ∃ s v, D s + U v = z)
    (hz : finrank ℝ Z = 12) (hy : finrank ℝ Y = 24)
    (hd : finrank ℝ (range D) = 11) : finrank ℝ (range J) = 23 := by
  have := hidden_count J D U linearLift onto
  omega
end ObsGeom
