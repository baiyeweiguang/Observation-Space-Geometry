import ObsGeom.DepthSpectrum
import Mathlib.Tactic.NormNum
/-! One cycle. Its alternating sign has already been absorbed into the depth
vector. The centered subspace is used as the domain X of the Rayleigh map. -/
noncomputable section
namespace ObsGeom
open scoped RealInnerProductSpace Topology
open Filter
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def cycleFit (s x : X) := x - (⟪s,x⟫/‖s‖^2) • s

theorem cycleFit_feasible (s x : X) (hs : s ≠ 0) : ⟪s,cycleFit s x⟫ = 0 := by
  rw [cycleFit,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)),sub_self]

theorem cycleFit_split (s x q : X) (hs : s ≠ 0) (hq : ⟪s,q⟫ = 0) :
    ‖x-q‖^2 = ⟪s,x⟫^2 / ‖s‖^2 + ‖cycleFit s x - q‖^2 := by
  let a := ⟪s,x⟫/‖s‖^2
  have h : ⟪a • s, cycleFit s x - q⟫ = 0 := by
    rw [real_inner_smul_left,inner_sub_right,cycleFit_feasible _ _ hs,hq,sub_self,mul_zero]
  have he : x-q = a • s + (cycleFit s x-q) := by unfold cycleFit a; abel
  rw [he,norm_add_sq_real,h,mul_zero,add_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  congr 1
  unfold a
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  field_simp

theorem cone_min_zero (A : X →ₗ[ℝ] Y) (r : X) (hr : r ≠ 0)
    (hn : ∃ v, v ≠ 0 ∧ A v = 0)
    (hm : ∀ᶠ x in 𝓝 r, ‖A r‖^2 / ‖r‖^2 ≤ ‖A x‖^2 / ‖x‖^2) :
    A r = 0 := by
  let L := ‖A r‖^2 / ‖r‖^2
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have he : ‖A r‖^2 = L * ‖r‖^2 := (div_mul_cancel₀ _ hp.ne').symm
  have hb : ∀ᶠ x in 𝓝 r, L * ‖x‖^2 ≤ ‖A x‖^2 := by
    filter_upwards [hm] with x hx
    by_cases hz : x = 0
    · simp [hz]
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp hx
  obtain ⟨v,hv,ha⟩ := hn
  have ht := interior_minimum A r L he hb v
  rw [ha,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  have hl : L ≤ 0 := nonpos_of_mul_nonpos_left ht (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hx : ‖A r‖^2 ≤ 0 := he.trans_le (mul_nonpos_of_nonpos_of_nonneg hl hp.le)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))

theorem separated_strict {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    (1:ℝ)/2 < 1/(a^2+(1-a)^2+b^2+(1-b)^2) := by
  have hp : 0 < a^2+(1-a)^2+b^2+(1-b)^2 := by positivity
  rw [lt_div_iff₀ hp]
  nlinarith [mul_pos ha (sub_pos.mpr ha'),mul_pos hb (sub_pos.mpr hb')]
end ObsGeom
