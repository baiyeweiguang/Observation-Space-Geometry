import OSGFull.ProbeAbsolute
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def epipolar (d : Rays) : Matrix (Fin 8) Slot ℝ :=
  Matrix.of fun i k => (d i).2 k.1 * (d i).1 k.2

theorem row_completion (d : Rays) (h : LinearIndependent ℝ (epipolar d).row) :
    ∃ p, Full (system d p) := by
  let A := (epipolar d).mulVecLin
  have hr : finrank ℝ (LinearMap.range A) = 8 := by
    change (epipolar d).rank = 8
    rw [rank_eq_finrank_span_row,finrank_span_eq_card h,Fintype.card_fin]
  have hk : finrank ℝ (LinearMap.ker A) = 1 := by
    have hh := A.finrank_range_add_finrank_ker
    rw [hr,finrank_pi,show Fintype.card Slot = 9 by simp [Slot]] at hh
    omega
  have hn : LinearMap.ker A ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hk
    contradiction
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨p,hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra! h0
    exact hx' (funext h0)
  have hspan : Submodule.span ℝ {x} = LinearMap.ker A :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      ((finrank_span_singleton hx').trans hk.symm)
  refine ⟨p,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (LinearMap.ker_eq_bot (f := (system d p).mulVecLin)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  change system d p *ᵥ y = 0 at hy
  have h0 : y p = 0 := by
    have he := congrFun hy (row.symm none)
    simpa [system,mulVec,dotProduct] using he
  have hm : y ∈ LinearMap.ker A := by
    change epipolar d *ᵥ y = 0
    funext i
    have he := congrFun hy (row.symm (some i))
    simpa [system,epipolar,mulVec,dotProduct] using he
  rw [← hspan] at hm
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hm
  change k * x p = 0 at h0
  rw [(mul_eq_zero.mp h0).resolve_right hp,zero_smul]

theorem eight_of_independent {s : Scene} (hs : legal s)
    (hr : LinearIndependent ℝ (epipolar (rays (image s))).row)
    (ho : ∀ k, s.2.1 ⨯₃ first s k ≠ 0) : Eight s :=
  ⟨hs,row_completion _ hr,ho⟩

/-- One index per two-coordinate measurement. -/
abbrev MeasurementIndex (C P : Type) :=
  (Unit ⊕ C × Bool) × Fin 8 × Bool ⊕ P × Bool

theorem measurement_count (C P : Type) [Fintype C] [Fintype P] :
    Fintype.card (MeasurementIndex C P) = 16 * (2 * Fintype.card C + 1) + 2 * Fintype.card P := by
  simp [MeasurementIndex]
  ring

end OSG.Probe
