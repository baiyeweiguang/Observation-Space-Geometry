import OSGFull.ProbeAnalyticAssemble
import OSGFull.ProbeConstruction
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type}

abbrev Boundary (C P : Type) := (C → (Fin 3 → V3) × V3) × (P → V3)

def coords (s : World C P) : Boundary C P :=
  (fun i => ((s.2.1 i).1.1,(s.2.1 i).1.2.1),s.2.2)

def coordinates (K : C → Camera) (L : P → V3) : Boundary C P :=
  (fun i => (fun j k => (K i).1 j k,(K i).2),L)

theorem coords_boundary (s : World C P) :
    coordinates (boundary s).1 (boundary s).2 = coords s := rfl

variable [Fintype C] [Fintype P]

theorem coords_frame_analytic (a : Camera) :
    ContDiff ℝ ω (fun s : World C P => coords (inFrame a s)) := by
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun i => ContDiff.prodMk ?_ ?_
    · refine contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
      change ContDiff ℝ ω (fun s : World C P => (rotation (s.2.1 i).1 * a.1ᵀ) j k)
      simp only [Matrix.mul_apply,Fin.sum_univ_three,rotation,Matrix.of_apply]
      fun_prop
    · change ContDiff ℝ ω (fun s : World C P => view a (s.2.1 i).1.2.1)
      refine contDiff_pi.mpr fun k => ?_
      simp only [view, mulVec, dotProduct, Fin.sum_univ_three]
      fun_prop
  · refine contDiff_pi.mpr fun j => ?_
    change ContDiff ℝ ω (fun s : World C P => view a (s.2.2 j))
    refine contDiff_pi.mpr fun k => ?_
    simp only [view, mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop

/-- An analytic extension of the inverse from realizable observations to
    an ambient neighborhood. Its values on realizable measurements give
    the boundary with the target reference pose and baseline length. -/
theorem physical_analytic_inverse {a : Camera} {s : World C P}
    (ha : Admissible a s) (hs : Test (inFrame a s)) :
    ∃ f : Measurements C P → Boundary C P, ContDiffAt ℝ ω f (direct a s) ∧
      f (direct a s) = coords s ∧
      ∀ᶠ y in 𝓝 (direct a s), ∀ b t, Admissible b t → direct b t = y →
        (inFrame b t).1.2.1 ≠ 0 ∧ f y = coords (matchTarget a s b t) := by
  obtain ⟨g,hg,he,hl⟩ := world_analytic_inverse hs
  rw [observe_frame ha] at hg he hl
  refine ⟨_,(coords_frame_analytic (reversed a)).contDiffAt.comp _ hg,?_,?_⟩
  · rw [Function.comp_apply,he,reverse_frame ha.reference.firstRot]
  filter_upwards [hl] with y hy b t ht eq
  obtain ⟨hn,hf⟩ := hy _ (physical_frame ht) ((observe_frame ht).trans eq)
  exact ⟨hn,congrArg (fun w => coords (inFrame (reversed a) w)) hf⟩

theorem physical_inverse {a : Camera} {s : World C P}
    (ha : Admissible a s) (hs : Test (inFrame a s)) :
    ∃ f : Measurements C P → Boundary C P, ContDiffAt ℝ 2 f (direct a s) ∧
      f (direct a s) = coords s ∧
      ∀ᶠ y in 𝓝 (direct a s), ∀ b t, Admissible b t → direct b t = y →
        (inFrame b t).1.2.1 ≠ 0 ∧ f y = coords (matchTarget a s b t) := by
  obtain ⟨f,hf,h⟩ := physical_analytic_inverse ha hs
  exact ⟨f,hf.of_le (by simp),h⟩

end OSG.Probe
