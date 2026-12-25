import ObsGeom.Shape
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Perspective geometry with arbitrary camera rotations, positive optical
depths and an arbitrary incidence pattern. A quotient by the incidence range
is a basis-free cycle space. No choice of spanning tree or gauge is needed. -/
noncomputable section
namespace ObsGeom
open Matrix
variable {I J E : Type*}

def scaledProper (M : M3) : Prop := ∃ s : ℝ, 0 < s ∧ ∃ U, Proper U ∧ M = s • U

theorem proper_transpose {R : M3} (h : Proper R) : Proper Rᵀ := by
  exact ⟨by rw [transpose_transpose]; exact Matrix.mul_eq_one_comm.mp h.1,
    by rw [det_transpose,h.2]⟩

theorem proper_product {R S : M3} (h : Proper R) (k : Proper S) : Proper (R*S) := by
  constructor
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,h.1,Matrix.one_mul,k.1]
  · rw [det_mul,h.2,k.2,mul_one]

theorem scaled_product {M N : M3} (h : scaledProper M) (k : scaledProper N) :
    scaledProper (M*N) := by
  obtain ⟨s,hs,R,hr,rfl⟩ := h
  obtain ⟨t,ht,S,hk,rfl⟩ := k
  refine ⟨s*t,mul_pos hs ht,R*S,proper_product hr hk,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem scaled_inverse {M : M3} (h : scaledProper M) :
    ∃ N, scaledProper N ∧ N*M = 1 ∧ M*N = 1 := by
  obtain ⟨s,hs,R,hr,rfl⟩ := h
  refine ⟨s⁻¹ • Rᵀ,⟨s⁻¹,inv_pos.mpr hs,Rᵀ,proper_transpose hr,rfl⟩,?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,hr.1]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,
      Matrix.mul_eq_one_comm.mp hr.1]

def frameCone (camera : E → I) (F : E → M3) : Prop :=
  (∀ e, scaledProper (F e)) ∧
  ∀ e f, camera e = camera f → ∃ s : ℝ, 0 < s ∧ F e = s • F f

theorem frameCone_iff (camera : E → I) (F : E → M3) :
    frameCone camera F ↔ ∃ U : I → M3, (∀ i, Proper (U i)) ∧
      ∀ e, ∃ z : ℝ, 0 < z ∧ F e = z • U (camera e) := by
  constructor
  · rintro ⟨hs,ht⟩
    have localFrame (i : I) : ∃ R : M3, Proper R ∧ ∀ e, camera e = i →
        ∃ z : ℝ, 0 < z ∧ F e = z • R := by
      by_cases h : ∃ e, camera e = i
      · obtain ⟨f,hf⟩ := h
        obtain ⟨t,hpos,R,hr,heq⟩ := hs f
        refine ⟨R,hr,fun e he => ?_⟩
        obtain ⟨s,hp,hm⟩ := ht e f (he.trans hf.symm)
        exact ⟨s*t,mul_pos hp hpos,by rw [hm,heq,smul_smul]⟩
      · exact ⟨1,⟨by simp,by simp⟩,fun e he => (h ⟨e,he⟩).elim⟩
    choose U hu hw using localFrame
    exact ⟨U,hu,fun e => hw (camera e) e rfl⟩
  · rintro ⟨U,hu,he⟩
    constructor
    · intro e
      obtain ⟨s,hp,hs⟩ := he e
      exact ⟨s,hp,_,hu _,hs⟩
    · intro e f hef
      obtain ⟨s,hp,hs⟩ := he e
      obtain ⟨t,hq,ht⟩ := he f
      exact ⟨s/t,div_pos hp hq,by rw [hs,ht,hef,smul_smul,div_mul_cancel₀ _ hq.ne']⟩

def differences (camera : E → I) (point : E → J) :
    ((I → V3) × (J → V3)) →ₗ[ℝ] (E → V3) where
  toFun p e := p.2 (point e) - p.1 (camera e)
  map_add' x y := by funext e; simp; abel
  map_smul' s p := by funext e; simp [smul_sub]

def rayColumn (u v : E → ℝ) : (E → M3) →ₗ[ℝ] (E → V3) where
  toFun F e := F e *ᵥ ![u e,v e,1]
  map_add' F G := by funext e; simp [add_mulVec]
  map_smul' s F := by funext e; simp [smul_mulVec]

def observationOperator (camera : E → I) (point : E → J) (u v : E → ℝ) :=
  (LinearMap.range (differences camera point)).mkQ ∘ₗ rayColumn u v

theorem cycle_kernel (camera : E → I) (point : E → J) (u v : E → ℝ) (F : E → M3) :
    observationOperator camera point u v F = 0 ↔
    ∃ C : I → V3, ∃ X : J → V3, ∀ e,
      X (point e) - C (camera e) = F e *ᵥ ![u e,v e,1] := by
  change (LinearMap.range (differences camera point)).mkQ (rayColumn u v F) = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨C,X⟩,he⟩
    exact ⟨C,X,fun e => congrFun he e⟩
  · rintro ⟨C,X,he⟩
    exact ⟨(C,X),funext he⟩

def calibratedImage (camera : E → I) (point : E → J) (u v : E → ℝ) : Prop :=
  ∃ R : I → M3, (∀ i, Proper (R i)) ∧ ∃ C : I → V3, ∃ X : J → V3, ∀ e,
    let p := R (camera e) *ᵥ (X (point e) - C (camera e))
    0 < p 2 ∧ p 0 / p 2 = u e ∧ p 1 / p 2 = v e

theorem ray_scaled (x y z : ℝ) : liftRay x y z = z • (![x,y,1] : V3) := by
  funext i
  fin_cases i <;> simp [liftRay,mul_comm]

theorem full_motion_kernel (camera : E → I) (point : E → J) (u v : E → ℝ) :
    calibratedImage camera point u v ↔
      ∃ F, frameCone camera F ∧ observationOperator camera point u v F = 0 := by
  constructor
  · rintro ⟨R,hr,C,X,h⟩
    let d e := X (point e) - C (camera e)
    let p e := R (camera e) *ᵥ d e
    let F e := p e 2 • (R (camera e))ᵀ
    refine ⟨F,(frameCone_iff _ _).mpr
      ⟨fun i => (R i)ᵀ,fun i => proper_transpose (hr i),fun e => ⟨_,(h e).1,rfl⟩⟩,
      (cycle_kernel _ _ _ _ _).mpr ⟨C,X,?_⟩⟩
    intro e
    have hw := (ray_iff (p e) (u e) (v e) (h e).1).mp (h e).2
    rw [ray_scaled] at hw
    unfold F
    rw [smul_mulVec, ← mulVec_smul, ← hw]
    unfold p
    rw [mulVec_mulVec, (hr (camera e)).1, one_mulVec]
  · rintro ⟨F,hf,hq⟩
    obtain ⟨U,hu,he⟩ := (frameCone_iff _ _).mp hf
    obtain ⟨C,X,h⟩ := (cycle_kernel _ _ _ _ _).mp hq
    refine ⟨fun i => (U i)ᵀ,fun i => proper_transpose (hu i), C,X,fun e => ?_⟩
    obtain ⟨z,hz,hF⟩ := he e
    have hg : (U (camera e))ᵀ *ᵥ (X (point e) - C (camera e)) = liftRay (u e) (v e) z := by
      rw [h e,hF,smul_mulVec,mulVec_smul,mulVec_mulVec,(hu _).1,one_mulVec,ray_scaled]
    dsimp only
    rw [hg]
    exact ⟨hz,(ray_iff _ _ _ hz).mpr rfl⟩
end ObsGeom
