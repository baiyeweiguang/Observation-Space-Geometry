import OSGFull.ObliqueMinimum
import OSGFull.PackingSphere
open ObsGeom OSG.Oblique
noncomputable section
namespace OSG.Packing

def guard (s : Scene) (D : ℝ) : Bool := decide (y s ≤ -(1/(4*D)))
def factor (s : Scene) (D : ℝ) := if guard s D then y s ^2 else 1
def denominator (s : Scene) (D : ℝ) := H s * factor s D * factor (flip s) D
def q₀ (D σ : ℝ) := σ^2/(4*D)^4

variable {s : Scene} {Y σ D : ℝ}
theorem truth (s : Scene) (D : ℝ) :
    (guard s D = true ↔ active s D) ∧ (guard (flip s) D = true ↔ 1/(4*D) ≤ x s) := by
  simp only [guard,decide_eq_true_eq,active,(flip_order s).2.1,neg_le_neg_iff,and_self]

theorem factor_lower (s : Scene) (hd : large Y σ D) :
    (1/(4*D))^2 ≤ factor s D := by
  have hp := hd.pos
  unfold factor
  split
  · next h =>
    have ht := (truth _ _).1.mp h
    have he : 1/(4*D) ≤ -(y s) := by unfold active at ht;linarith
    simpa using pow_le_pow_left₀ (by positivity) he 2
  · have he : 1/(4*D) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*D)).mpr (by linarith [hd.one])
    simpa using pow_le_pow_left₀ (by positivity) he 2

theorem positive_denominator (h : Valid s Y σ) (hd : large Y σ D) :
    0 < q₀ D σ ∧ q₀ D σ ≤ denominator s D := by
  have hp := hd.pos
  have hs := h.pos
  refine ⟨by unfold q₀;positivity,?_⟩
  rw [show q₀ D σ=σ^2*(1/(4*D))^2*(1/(4*D))^2 by unfold q₀;ring]
  have hf := factor_lower s hd
  have hf' := factor_lower (flip s) hd
  exact mul_le_mul (mul_le_mul h.sep hf (sq_nonneg _) h.posH.le) hf' (sq_nonneg _)
    (mul_nonneg h.posH.le ((sq_nonneg _).trans hf))

theorem switched (s : Scene) (D : ℝ) : denominator (flip s) D = denominator s D := by
  have he : flip (flip s) = s := by simp [Oblique.flip]
  rw [denominator,denominator,he,(flip_order s).2.2.2.2.2.2.2]
  ring

theorem main_numerator (h : Valid s Y σ) (D : ℝ) (z : ℝ × ℝ) :
    denominator s D * ordinary s z =
      rcLoss z.1 z.2 (x s) (y s) (v s) (a s) (b s) (c s) (e s) * factor s D * factor (flip s) D := by
  have hp := h.posH
  unfold denominator ordinary
  field_simp

theorem near_numerator (h : Valid s Y σ) (hd : large Y σ D) (hg : active s D) (z : ℝ × ℝ) :
    denominator s D * near s z =
      rcSmall z.1 z.2 (x s) (y s) (v s) (a s) (b s) (c s) (e s) * factor (flip s) D := by
  have hp := h.posH
  have hn := (negative hd hg).ne
  rw [denominator,show factor s D=y s^2 from if_pos ((truth _ _).1.mpr hg)]
  unfold near
  field_simp

theorem split_domain (h : Valid s Y σ) (hd : large Y σ D)
    (t : Fin 3 → ℝ) (q : Fin 4 → ℝ) (ht : normSq t=1) (hq : normSq q=1) :
    ∃ c : Atlas, ∃ z ∈ cube, atT c z=t ∧ atQ c z=q ∧
      (c.2.2.1 = true ↔ active s D) ∧ (c.2.2.2 = true ↔ active (flip s) D) ∧
      0 < q₀ D σ ∧ q₀ D σ ≤ denominator s D := by
  obtain ⟨_,c,z,hz,ht',hq',he⟩ := atlas_cover t q ht hq (guard s D) (guard (flip s) D)
  refine ⟨c,z,hz,ht',hq',?_,?_,positive_denominator h hd⟩
  · rw [he]; exact (truth _ _).1
  · rw [he]; exact (truth _ _).1
end OSG.Packing
