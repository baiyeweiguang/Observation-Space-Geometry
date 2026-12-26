import OSGFull.ProbeBoundaryInverse
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Index (C P : Type) :=
  (Fin 8 × Bool × Fin 2) ⊕ (C × Bool × Fin 8 × Bool × Fin 2) ⊕ (P × Bool × Fin 2)

variable {C P : Type}

def pixels (y : Measurements C P) : Index C P → ℝ
  | .inl (i,b,k) => y.1 i b k
  | .inr (.inl (j,d,i,b,k)) => y.2.1 j d i b k
  | .inr (.inr (j,b,k)) => y.2.2 j b k

def unpixels (x : Index C P → ℝ) : Measurements C P :=
  (fun i b k => x (.inl (i,b,k)),fun j d i b k => x (.inr (.inl (j,d,i,b,k))),
    fun j b k => x (.inr (.inr (j,b,k))))

theorem unpixels_pixels (y : Measurements C P) : unpixels (pixels y) = y := rfl

theorem pixels_continuous : Continuous (pixels (C := C) (P := P)) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨i,b,k⟩ | (⟨j,d,i,b,k⟩ | ⟨j,b,k⟩) <;> simp only [pixels] <;> fun_prop

variable [Fintype C] [Fintype P]

theorem unpixels_analytic : ContDiff ℝ ω (unpixels (C := C) (P := P)) := by
  unfold unpixels
  fun_prop

theorem residual_sq (y z : Measurements C P) :
    ∑ i, ((pixels y - pixels z) i)^2 = total y z := by
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_prod_type,Pi.sub_apply,pixels,total,
    cost,landCost,add_assoc]

theorem index_count : Fintype.card (Index C P) =
    32 + 64 * Fintype.card C + 4 * Fintype.card P := by
  simp [Index]
  ring

end OSG.Probe
