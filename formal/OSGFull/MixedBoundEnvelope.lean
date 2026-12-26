import OSGFull.MixedBoundTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Filter Module Set
open scoped Topology
noncomputable section
namespace OSG.MixedBound
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {r : ℕ}

def joined (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ) :
    (X × Y) × Coord r → ℝ := fun p => U (p.1.1,p.2) + V (p.2,p.1.2)

theorem joined_smooth (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ)
    (S : Set X) (T : Set Y) (Z : Set (Coord r))
    (hu : ∀ p ∈ S ×ˢ Z, ContDiffAt ℝ 2 U p) (hv : ∀ p ∈ Z ×ˢ T, ContDiffAt ℝ 2 V p) :
    ∀ p ∈ (S ×ˢ T) ×ˢ Z, ContDiffAt ℝ 2 (joined U V) p := by
  intro p hp
  have hl : ContDiffAt ℝ 2 (fun a : (X × Y) × Coord r => (a.1.1,a.2)) p := by fun_prop
  have hr : ContDiffAt ℝ 2 (fun a : (X × Y) × Coord r => (a.2,a.1.2)) p := by fun_prop
  exact ((hu (p.1.1,p.2) ⟨hp.1.1,hp.2⟩).comp p hl).add
    ((hv (p.2,p.1.2) ⟨hp.2,hp.1.2⟩).comp p hr)

theorem point_error (F : X × Coord r → ℝ) (S : Set X) (Z : Set (Coord r))
    (hc : Convex ℝ Z) (L : ℝ) (hl : 0 < L)
    (hs : ∀ p ∈ S ×ˢ Z, ContDiffAt ℝ 2 F p)
    (hb : ∀ p ∈ S ×ˢ Z, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ L)
    (x : X) (hx : x ∈ S) (z : Coord r) (hz : z ∈ interior Z)
    (hm : ∀ w ∈ Z, F (x,z) ≤ F (x,w)) (w : Coord r) (hw : w ∈ Z) :
    F (x,w) ≤ F (x,z) + L * ‖w-z‖ ^ 2 := by
  let d := w-z
  have he (t : ℝ) : (x,z) + t • ((0,d) : X × Coord r) = (x,z + t • d) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  have hpath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (x,z) + t • ((0,d) : X × Coord r) ∈ S ×ˢ Z := by
    rw [he]
    exact ⟨hx,hc.add_smul_sub_mem (interior_subset hz) hw ht⟩
  have ht : Tendsto (fun t : ℝ => z + t • d) (𝓝 0) (𝓝 z) := by
    simpa using (affine_deriv z d 0).continuousAt.tendsto
  have hm' : IsLocalMin (fun t : ℝ => F ((x,z) + t • (0,d))) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), F ((x,z) + (0:ℝ) • (0,d)) ≤ F ((x,z) + t • (0,d))
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hz)] with t hmem
    rw [zero_smul,add_zero,he]
    exact hm _ hmem
  have hh := affine_error F (x,z) (0,d) L hl
    (fun t ht' => ⟨hs _ (hpath t ht'),hb _ (hpath t ht')⟩) hm'
  simpa [d,Prod.mk_add_mk,Prod.norm_def] using hh

theorem envelope (K : X × Y → ℝ) (U : X × Coord r → ℝ) (V : Coord r × Y → ℝ)
    (S : Set X) (T : Set Y) (Z : Set (Coord r)) (hs : IsCompact S)
    (ht : IsCompact T) (hz : IsCompact Z) (hc : Convex ℝ Z)
    (hu : ∀ p ∈ S ×ˢ Z, ContDiffAt ℝ 2 U p) (hv : ∀ p ∈ Z ×ˢ T, ContDiffAt ℝ 2 V p)
    (hma : ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ Z, K (x,y) ≤ U (x,z) + V (z,y))
    (hmi : ∀ x ∈ S, ∀ y ∈ T, ∃ z ∈ interior Z, K (x,y) = U (x,z) + V (z,y)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∀ y ∈ T, ∃ z ∈ Z, ∀ w ∈ Z,
      U (x,w) + V (w,y) ≤ K (x,y) + L * ‖w-z‖ ^ 2 := by
  have hh := joined_smooth U V S T Z hu hv
  obtain ⟨L,hL,hb⟩ := hessian_bound (joined U V) _ ((hs.prod ht).prod hz) hh
  refine ⟨L,hL,?_⟩
  intro x hx y hy
  obtain ⟨z,hm,he⟩ := hmi x hx y hy
  refine ⟨z,interior_subset hm,?_⟩
  intro w hw
  rw [he]
  exact point_error (joined U V) _ Z hc L hL hh hb (x,y) ⟨hx,hy⟩ z hm
    (fun u hu' => he.ge.trans (hma x hx y hy u hu')) w hw

end OSG.MixedBound
