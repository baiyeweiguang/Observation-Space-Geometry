import OSGFull.Minimum
import OSGFull.Arc
noncomputable section
open OSG.Flow Filter Set Matrix
open scoped Topology
namespace OSG.Leg
variable {n : Type} [Fintype n] [DecidableEq n]

def tilt (S : X n → ℝ) (p x : X n) := S x + p ⬝ᵥ x

def pair : X n →L[ℝ] X n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

structure Regular (S : X n → ℝ) (K : Set (X n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  diff : ∀ x ∈ K, DifferentiableAt ℝ S x
  twice : ∀ x ∈ K, DifferentiableAt ℝ (row S) x
  pos : ∀ x ∈ K, (J (row S) x).PosDef

variable {S : X n → ℝ} {K : Set (X n)} {p x : X n}

theorem station (h : Regular S K) (hx : x ∈ interior K) (hm : IsMinOn (tilt S p) K x) :
    row S x = -p := by
  have H := (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hx)).fderiv_eq_zero
  have D : HasFDerivAt (tilt S p) (fderiv ℝ S x + pair p) x :=
    (h.diff _ (interior_subset hx)).hasFDerivAt.add (pair p).hasFDerivAt
  have e := D.fderiv.symm.trans H
  funext i
  have he := DFunLike.congr_fun e (Pi.single i 1)
  change row S x i + p ⬝ᵥ Pi.single i 1 = 0 at he
  rw [dotProduct_single_one] at he
  exact eq_neg_of_add_eq_zero_left he

theorem unique (h : Regular S K) (hx : x ∈ interior K) (hm : IsMinOn (tilt S p) K x)
    {z : X n} (hz : z ∈ K) (hne : z ≠ x) : tilt S p x < tilt S p z := by
  let d := z-x
  let y := fun t : ℝ => x+t • d
  let H := fun t => (row S (y t) + p) ⬝ᵥ d
  let G := fun t => d ⬝ᵥ J (row S) (y t) *ᵥ d
  have hd (t : ℝ) : HasDerivAt y d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hy (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y t ∈ K :=
    h.convex.add_smul_sub_mem (interior_subset hx) hz ht
  have hE (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (tilt S p ∘ y) (H t) t := by
    unfold H
    rw [add_dotProduct,row_dot]
    exact ((h.diff _ (hy t ht)).hasFDerivAt.add (pair p).hasFDerivAt).comp_hasDerivAt t (hd t)
  have hH (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (G t) t := by
    have hr := h.twice _ (hy t ht)
    have hp := (hr.hasFDerivAt.comp_hasDerivAt t (hd t)).add_const p
    have e := Curvature.pairing (fun r => row S (y r)+p) (fun _ => d) _ 0 t
      (hasDerivAt_pi.mp hp) (fun i => hasDerivAt_const t (d i))
    dsimp [G]
    rw [applied_J _ _ _ hr,dotProduct_comm]
    simpa only [H,dotProduct_zero,add_zero] using e
  have h0 : H 0 = 0 := by simp [H,y,station h hx hm]
  have hG (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < G t := by
    simpa only [G,star_trivial] using (h.pos _ (hy t ht)).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have e := strict_directional_test _ _ _ hE hH h0 hG
  simpa [y,d] using e

omit [DecidableEq n] in
theorem continuous_tilt (p : X n) (hd : DifferentiableAt ℝ S x) :
    ContinuousAt (tilt S p) x := hd.continuousAt.add (pair p).continuous.continuousAt

theorem minimizers (h : Regular S K) (hne : K.Nonempty) :
    ∃ g : X n → X n, ∀ p, g p ∈ K ∧ IsMinOn (tilt S p) K (g p) := by
  have ex (p : X n) := h.compact.exists_isMinOn hne
    (show ContinuousOn (tilt S p) K from fun y hy =>
      (continuous_tilt p (h.diff _ hy)).continuousWithinAt)
  choose g hg hm using ex
  exact ⟨g,fun p => ⟨hg p,hm p⟩⟩

end OSG.Leg
