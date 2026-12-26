import OSGFull.ProbeAssemble
import OSGFull.ProbePieces
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {C P : Type}

def fixGauge (s t : World C P) := commonScale (amount s.1 t.1) t

theorem fixed_target {s t : World C P} (hs : Test s) (h : len t.1.2.1 = len s.1.2.1) :
    fixGauge s t = t := by
  rw [fixGauge,amount,h,mul_inv_cancel₀ (len_pos (center_ne hs.refs)).ne',common_one]

theorem assemble_scaled {s t : World C P} (ht : Physical t)
    (h : ∀ i b, pieceScales s t i b ≠ 0) (hq : Separated (scaledParts s t)) :
    assemble (scaledParts s t) = fixGauge s t :=
  Prod.ext rfl (Prod.ext
    (funext fun i => body_join ht.refs.1 (t.2.1 i) _ (pieceScales s t i) (h i) (hq.bodies i))
    (funext fun j => land_join ht.refs.1 (t.2.2 j) (ht.points j) _ (hq.lands j)))

variable [Fintype C] [Fintype P]

/-- A single smooth inverse on the observation neighborhood controls
    all physical realizations, including ones initially outside any
    prescribed parameter neighborhood. -/
theorem world_inverse {s : World C P} (hs : Test s) :
    ∃ f : Measurements C P → World C P, ContDiffAt ℝ 1 f (observe s) ∧
      f (observe s) = s ∧
      ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
        t.1.2.1 ≠ 0 ∧ f y = fixGauge s t := by
  obtain ⟨g,hg,he,hl⟩ := parts_inverse hs
  have ha : Separated (g (observe s)) := he.symm ▸ target_separated hs
  have hv : ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
      t.1.2.1 ≠ 0 ∧ (assemble ∘ g) y = fixGauge s t := by
    filter_upwards [hl,hg.continuousAt.tendsto.eventually (separated_near ha)]
      with y hy hn t ht eq
    obtain ⟨h₁,h₂,h₃⟩ := hy _ ht eq
    rw [Function.comp_apply,h₃]
    exact ⟨h₁,assemble_scaled ht h₂ (h₃ ▸ hn)⟩
  exact ⟨_,(assemble_smooth ha).comp (observe s) hg,
    (hv.self_of_nhds s hs.physical rfl).2.trans (fixed_target hs rfl),hv⟩

end OSG.Probe
