import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Filter Module
open scoped Topology
noncomputable section
namespace OSG.Wheel
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem rank_open (n : ℕ) :
    IsOpen {L : X →L[ℝ] Y | n ≤ finrank ℝ (LinearMap.range L.toLinearMap)} := by
  convert isOpen_setOf_nat_le_rank (𝕜 := ℝ) (E := X) (F := Y) n using 1
  ext L
  simp only [Set.mem_setOf_eq,LinearMap.rank,← finrank_eq_rank,Nat.cast_le]

theorem regular_near [FiniteDimensional ℝ X] (f : X → Y) (x : X)
    (hf : ContDiffAt ℝ 1 f x) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ a ∈ U, ∀ᶠ b in 𝓝 a, ContDiffAt ℝ 1 f b ∧
      finrank ℝ (LinearMap.range (fderiv ℝ f b).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ f a).toLinearMap) := by
  let V := interior (U ∩ {y | ContDiffAt ℝ 1 f y})
  let r := fun y => finrank ℝ (LinearMap.range (fderiv ℝ f y).toLinearMap)
  have hx : x ∈ V :=
    mem_interior_iff_mem_nhds.mpr (inter_mem hu (hf.eventually (by norm_num)))
  have hb : BddAbove (r '' V) := by
    refine ⟨finrank ℝ X,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (fderiv ℝ f y).toLinearMap.finrank_range_le
  obtain ⟨a,ha,he⟩ := Nat.sSup_mem ((show V.Nonempty from ⟨x,hx⟩).image r) hb
  have hc : ContDiffAt ℝ 1 f a := (interior_subset ha).2
  have hl : ∀ᶠ b in 𝓝 a, r a ≤ r b := by
    have hevent : ∀ᶠ L in 𝓝 (fderiv ℝ f a), r a ≤ finrank ℝ (LinearMap.range L.toLinearMap) :=
      (rank_open (X := X) (Y := Y) (r a)).mem_nhds (show r a ≤ r a from le_rfl)
    exact (hc.continuousAt_fderiv (by norm_num)).eventually hevent
  refine ⟨a,(interior_subset ha).1,?_⟩
  filter_upwards [isOpen_interior.mem_nhds ha,hl] with b h hle
  refine ⟨(interior_subset h).2,le_antisymm ?_ hle⟩
  change r b ≤ r a
  rw [he]
  exact le_csSup hb (Set.mem_image_of_mem r h)

end OSG.Wheel
