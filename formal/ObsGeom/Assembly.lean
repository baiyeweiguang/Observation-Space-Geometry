import ObsGeom.FrameCone
import ObsGeom.DepthSpectrum
import Mathlib.Tactic.NormNum
/-! The algebra of frames before imposing incidence, the stabilizer of a
cycle, and a quadratic correction certificate for a lifted Rayleigh quotient. -/
noncomputable section
namespace ObsGeom
open Matrix

variable {I E : Type*}

theorem frameCone_one (camera : E → I) : frameCone camera (fun _ => 1) := by
  refine (frameCone_iff _ _).mpr ⟨fun _ => 1,fun _ => ⟨by simp,by simp⟩,?_⟩
  exact fun _ => ⟨1,one_pos,by simp⟩

theorem frameCone_mul (camera : E → I) {F G : E → M3}
    (hf : frameCone camera F) (hg : frameCone camera G) :
    frameCone camera (fun e => F e * G e) := by
  refine ⟨fun e => scaled_product (hf.1 e) (hg.1 e),fun e f he => ?_⟩
  obtain ⟨a,ha,h₁⟩ := hf.2 e f he
  obtain ⟨b,hb,h₂⟩ := hg.2 e f he
  exact ⟨a*b,mul_pos ha hb,by dsimp only; rw [h₁,h₂,Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩

theorem frameCone_inverse (camera : E → I) {F : E → M3}
    (hf : frameCone camera F) :
    ∃ G, frameCone camera G ∧ (∀ e, F e * G e = 1) ∧ (∀ e, G e * F e = 1) := by
  obtain ⟨U,hu,h⟩ := (frameCone_iff _ _).mp hf
  choose z hz he using h
  let G (e : E) := (z e)⁻¹ • (U (camera e))ᵀ
  refine ⟨G,(frameCone_iff _ _).mpr ⟨fun i => (U i)ᵀ,fun i => proper_transpose (hu i),
    fun e => ⟨_,inv_pos.mpr (hz e),rfl⟩⟩,fun e => ?_,fun e => ?_⟩
  · unfold G
    rw [he e,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ (hz e).ne',
      one_smul,Matrix.mul_eq_one_comm.mp (hu _).1]
  · unfold G
    rw [he e,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (hz e).ne',
      one_smul,(hu _).1]

/-- Each d here already includes the sign of the oriented cycle. -/
theorem preserve_cycle_iff [Fintype E] (L : E → M3) :
    (∀ d : E → V3, ∑ e, d e = 0 → ∑ e, L e *ᵥ d e = 0) ↔
      ∀ e f, L e = L f := by
  classical
  constructor
  · intro hc e f
    apply Matrix.mulVec_injective
    funext v
    let d (i : E) := (if i=e then v else 0) - (if i=f then v else 0)
    have h := hc d (by simp [d,Finset.sum_sub_distrib])
    have hw (i : E) : L i *ᵥ d i =
        (if i=e then L i *ᵥ v else 0) - (if i=f then L i *ᵥ v else 0) := by
      unfold d
      rw [mulVec_sub]
      split_ifs <;> simp
    simp only [hw,Finset.sum_sub_distrib] at h
    simpa using sub_eq_zero.mp h
  · intro he d hd
    by_cases h : Nonempty E
    · obtain ⟨i⟩ := h
      calc
        ∑ e, L e *ᵥ d e = ∑ e, L i *ᵥ d e := Finset.sum_congr rfl fun e _ => by rw [he e i]
        _ = L i *ᵥ (∑ e, d e) := by
          let A : V3 →ₗ[ℝ] V3 := Matrix.mulVecLin (L i)
          exact (map_sum A d Finset.univ).symm
        _ = 0 := by rw [hd,mulVec_zero]
    · have inst : IsEmpty E := not_nonempty_iff.mp h
      simp

theorem pointwise_not_closed :
    (1:ℝ)-2-3+4=0 ∧ (1:ℝ)^2-2^2-3^2+4^2 ≠ 0 := by norm_num

/-- Quadratic functions vanishing on realizable lifts can shift a spectral
bound without changing any physical value. -/
theorem corrected_bound {U K : Type*} (lift : K → U) (num den corr : U → ℝ) (L : ℝ)
    (pos : ∀ k, 0 < den (lift k)) (rel : ∀ k, corr (lift k) = 0)
    (psd : ∀ x, 0 ≤ num x - L * den x + corr x) :
    ∀ k, L ≤ num (lift k) / den (lift k) := by
  intro k
  apply (le_div_iff₀ (pos k)).mpr
  have hm := psd (lift k)
  rw [rel,add_zero] at hm
  exact sub_nonneg.mp hm

theorem corrected_optimal {U K : Type*} (lift : K → U) (num den corr : U → ℝ) (L : ℝ)
    (pos : ∀ k, 0 < den (lift k)) (rel : ∀ k, corr (lift k) = 0)
    (psd : ∀ x, 0 ≤ num x - L * den x + corr x)
    (k : K) (touch : num (lift k) - L * den (lift k) + corr (lift k) = 0) :
    ∀ j, num (lift k) / den (lift k) ≤ num (lift j) / den (lift j) := by
  rw [rel, add_zero, sub_eq_zero] at touch
  rw [touch, mul_div_cancel_right₀ _ (pos k).ne']
  exact corrected_bound lift num den corr L pos rel psd
end ObsGeom
