import OSGFull.ManyCamera
import ObsGeom.FrameCone
open Matrix ObsGeom Module
noncomputable section
namespace OSG.Cycle

variable {I J E R : Type}

/-- The oriented incidence map on scalar vertex potentials. -/
def difference (camera : E → I) (point : E → J) :
    (I → ℝ) × (J → ℝ) →ₗ[ℝ] E → ℝ where
  toFun p e := p.2 (point e) - p.1 (camera e)
  map_add' x y := by funext e; simp; abel
  map_smul' t p := by funext e; simp [mul_sub]

variable [Fintype E] [Fintype R] (camera : E → I) (point : E → J)

/-- A cycle basis has independent rows and kills exactly the differences. -/
def CycleBasis (B : Matrix R E ℝ) : Prop :=
  B.rank = Fintype.card R ∧
    LinearMap.ker B.mulVecLin = LinearMap.range (difference camera point)

def count := finrank ℝ ((E → ℝ) ⧸ LinearMap.range (difference camera point))

theorem exists_basis : ∃ B : Matrix (Fin (count camera point)) E ℝ, CycleBasis camera point B := by
  classical
  let S := LinearMap.range (difference camera point)
  let f : ((E → ℝ) ⧸ S) ≃ₗ[ℝ] Fin (count camera point) → ℝ :=
    (Module.finBasis ℝ ((E → ℝ) ⧸ S)).equivFun
  let g := f.toLinearMap.comp S.mkQ
  let B := LinearMap.toMatrix' g
  have he : B.mulVecLin = g := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec g v
  refine ⟨B,?_,?_⟩
  · have ht : LinearMap.range g = ⊤ :=
      LinearMap.range_eq_top.mpr (f.surjective.comp S.mkQ_surjective)
    rw [Matrix.rank,he,ht]
    simp
  · rw [he]
    change LinearMap.ker g = S
    ext x
    rw [LinearMap.mem_ker,← S.ker_mkQ,LinearMap.mem_ker]
    exact f.map_eq_zero_iff

theorem integrate (B : Matrix R E ℝ) (h : CycleBasis camera point B) (d : E → V3) :
    (∀ k, B *ᵥ (fun e => d e k) = 0) ↔
      ∃ C : I → V3, ∃ X : J → V3, ∀ e, X (point e) - C (camera e) = d e := by
  have he (k : Fin 3) : B *ᵥ (fun e => d e k) = 0 ↔
      ∃ p : (I → ℝ) × (J → ℝ), difference camera point p = fun e => d e k := by
    rw [← mulVecLin_apply,← LinearMap.mem_ker,h.2,LinearMap.mem_range]
  simp_rw [he]
  constructor
  · intro hg
    choose p hp using hg
    exact ⟨fun i k => (p k).1 i,fun j k => (p k).2 j,fun e => funext fun k => congrFun (hp k) e⟩
  · rintro ⟨C,X,hx⟩ k
    exact ⟨(fun i => C i k,fun j => X j k),funext fun e => congrFun (hx e) k⟩

end OSG.Cycle
