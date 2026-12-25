import ObsGeom.FrameCone
import ObsGeom.DepthSpectrum

/-! Reprojection cost for all cameras and points. The quotient operator can be
redundant or have rank zero. No compactness of the outer domain is assumed. -/
noncomputable section
namespace ObsGeom
open Matrix LinearMap
open scoped RealInnerProductSpace

section Metric
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]

def flatPoint (S : Submodule ℝ Y) (p y : Y) := p + S.starProjection (y-p)

theorem flat_point_mem (S : Submodule ℝ Y) (p y : Y) :
    flatPoint S p y - p ∈ S := by
  rw [flatPoint, add_sub_cancel_left]
  exact S.starProjection_apply_mem _

theorem flat_cost (S : Submodule ℝ Y) (y p q : Y) (hq : q-p ∈ S) :
    ‖y-q‖^2 = ‖Sᗮ.starProjection (y-p)‖^2 + ‖flatPoint S p y-q‖^2 := by
  have hsub : flatPoint S p y - q ∈ S := by
    simpa using S.sub_mem (flat_point_mem S p y) hq
  have orth := (Submodule.mem_orthogonal' S _).mp
    (Sᗮ.starProjection_apply_mem (y-p)) _ hsub
  have he : y-q = Sᗮ.starProjection (y-p) + (flatPoint S p y-q) := by
    rw [Submodule.starProjection_orthogonal]
    change y-q = y-p-S.starProjection (y-p) + (p+S.starProjection (y-p)-q)
    abel
  rw [he,norm_add_sq_real,orth,mul_zero,add_zero]

theorem flat_value (S : Submodule ℝ Y) (p y : Y) :
    ‖y-flatPoint S p y‖^2 = ‖Sᗮ.starProjection (y-p)‖^2 := by
  rw [flat_cost S y p _ (flat_point_mem S p y),sub_self,norm_zero]
  ring

/-- For fixed axes and depths, this is the cost of the best corrected image
as a quadratic form in homogeneous roll coordinates. -/
theorem roll_gram_profile {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (T : U →ₗ[ℝ] Y) (g : U) (S : Submodule ℝ Y)
    (p : Y) (ell : U →ₗ[ℝ] ℝ) (ho : ell g = 1) :
    let K := Sᗮ.starProjection.toLinearMap ∘ₗ (T - ell.smulRight p)
    ‖T g - flatPoint S p (T g)‖^2 = ⟪g, adjoint K (K g)⟫ := by
  dsimp only
  rw [flat_value,adjoint_inner_right,real_inner_self_eq_norm_sq]
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smulRight_apply,ho,one_smul]
  rfl
end Metric

section Pinhole
variable {I J E : Type*} [Fintype E]
abbrev Photo (E : Type*) := EuclideanSpace ℝ (E ⊕ E)
def pixelsX (u : Photo E) : E → ℝ := fun e => u (.inl e)
def pixelsY (u : Photo E) : E → ℝ := fun e => u (.inr e)

def tangentRays (F : E → M3) : Photo E →ₗ[ℝ] (E → V3) where
  toFun u e := F e *ᵥ ![pixelsX u e, pixelsY u e,0]
  map_add' u v := by
    funext e
    simp only [Pi.add_apply,← mulVec_add]
    congr 1
    funext i
    fin_cases i <;> simp [pixelsX,pixelsY]
  map_smul' s u := by
    funext e
    change _ = s • (F e *ᵥ ![pixelsX u e, pixelsY u e,0])
    rw [← mulVec_smul]
    congr 1
    funext i
    fin_cases i <;> simp [pixelsX,pixelsY]

def incidenceFiber (camera : E → I) (point : E → J) (F : E → M3) :=
  ker ((range (differences camera point)).mkQ ∘ₗ tangentRays F)

def fitsFrame (camera : E → I) (point : E → J) (F : E → M3) (p : Photo E) :=
  observationOperator camera point (pixelsX p) (pixelsY p) F = 0

theorem affine_fiber_iff (camera : E → I) (point : E → J)
    (F : E → M3) (p q : Photo E) (hp : fitsFrame camera point F p) :
    fitsFrame camera point F q ↔ q-p ∈ incidenceFiber camera point F := by
  have hd : tangentRays F (q-p) =
      rayColumn (pixelsX q) (pixelsY q) F - rayColumn (pixelsX p) (pixelsY p) F := by
    funext e
    change F e *ᵥ _ = F e *ᵥ _ - F e *ᵥ _
    rw [← mulVec_sub]
    congr 1
    funext i
    fin_cases i <;> simp [pixelsX,pixelsY]
  unfold fitsFrame observationOperator at hp ⊢
  simp only [incidenceFiber,mem_ker,LinearMap.comp_apply]
  rw [hd,map_sub]
  rw [LinearMap.comp_apply] at hp
  rw [hp,sub_zero]

theorem full_motion_threshold (camera : E → I) (point : E → J) (y : Photo E) (t : ℝ) :
    (∃ q : Photo E, calibratedImage camera point (pixelsX q) (pixelsY q) ∧ ‖y-q‖^2 ≤ t) ↔
    ∃ F p, frameCone camera F ∧ fitsFrame camera point F p ∧
        ‖(incidenceFiber camera point F)ᗮ.starProjection (y-p)‖^2 ≤ t := by
  constructor
  · rintro ⟨q,hq,ht⟩
    obtain ⟨F,hf,h⟩ := (full_motion_kernel _ _ _ _).mp hq
    refine ⟨F,q,hf,h,?_⟩
    have hc := flat_cost (incidenceFiber camera point F) y q q (by simp)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hc.symm.le.trans ht)
  · rintro ⟨F,p,hf,hp,ht⟩
    let S := incidenceFiber camera point F
    refine ⟨flatPoint S p y,(full_motion_kernel _ _ _ _).mpr
      ⟨F,hf,(affine_fiber_iff camera point F p _ hp).mpr (flat_point_mem S p y)⟩,?_⟩
    rw [flat_value]
    exact ht
end Pinhole
end ObsGeom
