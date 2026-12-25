import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An oriented shape chart in three dimensions. Vectors are columns.
The third channel of each point is six times the oriented tetrahedral volume.
The nonzero determinant hypothesis concerns only the anchor triangle. -/
noncomputable section
namespace ObsGeom
open Matrix

abbrev V3 := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def frame (a b : V3) : M3 := ![a, b, a ⨯₃ b]
def areaSq (a b : V3) := (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b)^2
def Proper (R : M3) : Prop := Rᵀ * R = 1 ∧ R.det = 1

theorem frame_det (a b : V3) : (frame a b).det = areaSq a b := by
  unfold frame areaSq
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
      cross_dot_cross, dotProduct_comm b a, pow_two]

theorem frame_gram (a b : V3) : frame a b * (frame a b)ᵀ =
    !![a ⬝ᵥ a, a ⬝ᵥ b, 0; a ⬝ᵥ b, b ⬝ᵥ b, 0; 0, 0, areaSq a b] := by
  have entry (i j : Fin 3) : (frame a b * (frame a b)ᵀ) i j =
      frame a b i ⬝ᵥ frame a b j := rfl
  have h₁ := dotProduct_comm b a
  have h₂ := dotProduct_comm (a ⨯₃ b) a
  have h₃ := dotProduct_comm (a ⨯₃ b) b
  ext i j
  rw [entry]
  fin_cases i <;> fin_cases j <;>
    simp [frame, h₁, h₂, h₃, areaSq, cross_dot_cross, pow_two]

theorem proper_dot {R : M3} (h : Proper R) (a b : V3) :
    (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h.1, one_mulVec]

theorem proper_volume {R : M3} (h : Proper R) (a b x : V3) :
    (R *ᵥ x) ⬝ᵥ ((R *ᵥ a) ⨯₃ (R *ᵥ b)) = x ⬝ᵥ (a ⨯₃ b) := by
  have hm : (![R *ᵥ x, R *ᵥ a, R *ᵥ b] : M3) = Matrix.of ![x, a, b] * Rᵀ := by
    ext i j
    change _ = (![x, a, b] i ᵥ* Rᵀ) j
    rw [vecMul_transpose]
    fin_cases i <;> rfl
  rw [triple_product_eq_det, hm, det_mul, det_transpose, h.2, mul_one]
  exact (triple_product_eq_det x a b).symm

theorem proper_code {R : M3} (h : Proper R) (a b x : V3) :
    frame (R *ᵥ a) (R *ᵥ b) *ᵥ (R *ᵥ x) = frame a b *ᵥ x := by
  funext i
  fin_cases i
  · exact proper_dot h a x
  · exact proper_dot h b x
  · change ((R *ᵥ a) ⨯₃ (R *ᵥ b)) ⬝ᵥ (R *ᵥ x) = (a ⨯₃ b) ⬝ᵥ x
    rw [dotProduct_comm, proper_volume h, dotProduct_comm]

theorem align_frames {F G : M3} (h : F * Fᵀ = G * Gᵀ)
    (hd : F.det = G.det) (h0 : G.det ≠ 0) :
    Proper (G⁻¹ * F) ∧ G * (G⁻¹ * F) = F := by
  have u : IsUnit G.det := isUnit_iff_ne_zero.mpr h0
  refine ⟨⟨Matrix.mul_eq_one_comm.mpr ?_, ?_⟩, G.mul_nonsing_inv_cancel_left F u⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, h,
      Matrix.mul_assoc G, ← Matrix.transpose_mul, G.nonsing_inv_mul u,
      transpose_one, Matrix.mul_one, G.nonsing_inv_mul u]
  · rw [det_mul, hd, G.det_nonsing_inv_mul_det u]

def off {ι : Type*} (P : ι → V3) (o j : ι) : V3 := P j - P o
def base {ι : Type*} (P : ι → V3) (o i k : ι) : M3 :=
  frame (off P o i) (off P o k)

/-- Three anchor Gram entries plus the three coordinates for each other point.
Codes of the anchors themselves are redundant and included for ease of indexing. -/
def SameShape {ι : Type*} (P Q : ι → V3) (o i k : ι) : Prop :=
  off P o i ⬝ᵥ off P o i = off Q o i ⬝ᵥ off Q o i ∧
  off P o i ⬝ᵥ off P o k = off Q o i ⬝ᵥ off Q o k ∧
  off P o k ⬝ᵥ off P o k = off Q o k ⬝ᵥ off Q o k ∧
  ∀ j, base P o i k *ᵥ off P o j = base Q o i k *ᵥ off Q o j

theorem shape_iff_rigid {ι : Type*} (P Q : ι → V3) (o i k : ι)
    (hn : areaSq (off P o i) (off P o k) ≠ 0) :
    SameShape P Q o i k ↔ ∃ R : M3, Proper R ∧ ∃ t : V3, ∀ j, Q j = R *ᵥ P j + t := by
  constructor
  · rintro ⟨h₁, h₂, h₃, hc⟩
    have hd : (base P o i k).det = (base Q o i k).det := by
      simp only [base, frame_det, areaSq, h₁, h₂, h₃]
    have hg : base P o i k * (base P o i k)ᵀ = base Q o i k * (base Q o i k)ᵀ := by
      simp only [base, frame_gram, areaSq, h₁, h₂, h₃]
    have hq : (base Q o i k).det ≠ 0 := by rw [← hd, base, frame_det]; exact hn
    let R := (base Q o i k)⁻¹ * base P o i k
    obtain ⟨hr, he⟩ := align_frames hg hd hq
    refine ⟨R, hr, Q o - R *ᵥ P o, ?_⟩
    intro j
    have hm : off Q o j = R *ᵥ off P o j := by
      apply Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
      rw [mulVec_mulVec, show base Q o i k * R = base P o i k from he, hc j]
    unfold off at hm
    rw [mulVec_sub] at hm
    exact (sub_eq_iff_eq_add.mp hm).trans (by abel)
  · rintro ⟨R, hr, t, ht⟩
    have hoff (j : ι) : off Q o j = R *ᵥ off P o j := by
      simp only [off, ht, add_sub_add_right_eq_sub, mulVec_sub]
    unfold SameShape base
    simp [hoff, proper_dot hr, proper_code hr]

/-- A pinhole ray at positive depth, in normalized coordinates. -/
def liftRay (x y z : ℝ) : V3 := ![x*z, y*z, z]
theorem ray_iff (p : V3) (x y : ℝ) (hz : 0 < p 2) :
    p 0 / p 2 = x ∧ p 1 / p 2 = y ↔ p = liftRay x y (p 2) := by
  rw [div_eq_iff hz.ne', div_eq_iff hz.ne']
  constructor
  · rintro ⟨h,k⟩
    funext j
    fin_cases j
    · exact h
    · exact k
    · rfl
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
/-- Exact elimination of the pose of one calibrated camera observing any
number of points. No restriction on the position of non-anchor points. -/
theorem camera_iff_shape {ι : Type*} (P : ι → V3) (o i k : ι)
    (hn : areaSq (off P o i) (off P o k) ≠ 0) (x y : ι → ℝ) :
    (∃ R : M3, Proper R ∧ ∃ t : V3, ∀ j,
      let p := R *ᵥ P j + t
      0 < p 2 ∧ p 0 / p 2 = x j ∧ p 1 / p 2 = y j) ↔
    ∃ z : ι → ℝ, (∀ j, 0 < z j) ∧
      SameShape P (fun j => liftRay (x j) (y j) (z j)) o i k := by
  constructor
  · rintro ⟨R, h, t, hv⟩
    refine ⟨fun j => (R *ᵥ P j + t) 2, fun j => (hv j).1, ?_⟩
    apply (shape_iff_rigid _ _ o i k hn).mpr
    exact ⟨R, h, t, fun j => ((ray_iff _ _ _ (hv j).1).mp (hv j).2).symm⟩
  · rintro ⟨z, hz, hs⟩
    obtain ⟨R, h, t, hv⟩ := (shape_iff_rigid _ _ o i k hn).mp hs
    refine ⟨R, h, t, fun j => ?_⟩
    dsimp only
    rw [← hv j]
    exact ⟨hz j, (ray_iff _ _ _ (hz j : 0 < (liftRay (x j) (y j) (z j)) 2)).mpr rfl⟩

/-- Pinhole projection derivative along any differentiable one-dimensional path. -/
theorem pinhole_deriv {x z : ℝ → ℝ} {dx dz t : ℝ}
    (hx : HasDerivAt x dx t) (hz : HasDerivAt z dz t) (hp : 0 < z t) :
    HasDerivAt (fun s => x s / z s) ((dx * z t - x t * dz) / z t ^ 2) t :=
  hx.div hz hp.ne'

/-- At a plane, a normal displacement is invisible to squared height to first order. -/
theorem planar_loss (c : ℝ) : HasDerivAt (fun t : ℝ => c + t*t) 0 0 := by
  rw [hasDerivAt_const_add_iff]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ)))

theorem signed_height (a b w : V3) :
    HasDerivAt (fun t : ℝ => (w + t • (a ⨯₃ b)) ⬝ᵥ (a ⨯₃ b)) (areaSq a b) 0 := by
  simp_rw [add_dotProduct, smul_dotProduct, cross_dot_cross, dotProduct_comm b a]
  unfold areaSq
  rw [pow_two, hasDerivAt_const_add_iff]
  simpa [smul_eq_mul] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) * (a ⬝ᵥ b)))

end ObsGeom
