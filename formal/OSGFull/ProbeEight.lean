import OSGFull.ProbeRecovery
import OSGFull.ProbeRank
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

/-- Eight independent epipolar rows, witnessed by a complementary
    coordinate row, and all tracks off the true baseline. -/
structure Eight (s : Scene) : Prop where
  physical : legal s
  rank : ∃ p, Full (system (rays (image s)) p)
  off : ∀ k, s.2.1 ⨯₃ first s k ≠ 0

variable {s : Scene}

theorem chart_of_eight (h : Eight s) :
    ∃ p j, Regular (rays (image s)) p 0 j := by
  obtain ⟨p,hp⟩ := h.rank
  refine ⟨p,rank_frame (scene_fit h.physical) hp ?_⟩
  intro k he
  apply h.off k
  rw [← ray_pixel _ (h.physical.2.1 k),map_smul]
  exact congrArg (fun x : V3 => first s k 2 • x) he |>.trans (smul_zero _)

theorem center_ne (h : Eight s) : s.2.1 ≠ 0 := by
  obtain ⟨p,hp⟩ := h.rank
  exact baseline_ne (scene_fit h.physical) hp

def stretch (c : ℝ) (s : Scene) : Scene := (s.1,c • s.2)
def gauge (a s : Scene) : Scene := stretch (len a.2.1) (normalized s)

theorem stretch_smooth (c : ℝ) : ContDiff ℝ 1 (stretch c) := by
  unfold stretch
  fun_prop

theorem gauge_eq (a : Scene) (ha : a.2.1 ≠ 0)
    (hs : len s.2.1 = len a.2.1) : gauge a s = s := by
  have he := (len_pos ha).ne'
  simp [gauge,stretch,normalized,dir,hs,smul_smul,mul_inv_cancel₀ he]

/-- The inverse on the measured images recovers target-scale scene
    coordinates even for realisations far from the target. -/
theorem calibrated_inverse (h : Eight s) :
    ∃ f : Image → Scene, ContDiffAt ℝ 1 f (image s) ∧
      ∀ᶠ y in 𝓝 (image s), ∀ a, legal a → image a = y →
        a.2.1 ≠ 0 ∧ f y = gauge s a := by
  obtain ⟨p,j,hr⟩ := chart_of_eight h
  refine ⟨stretch (len s.2.1) ∘ reconstruct p 0 j,
    (stretch_smooth _).contDiffAt.comp _ (reconstruct_smooth h.physical hr),?_⟩
  filter_upwards [nearby_rays hr] with y hy a ha he
  subst y
  exact ⟨baseline_ne (scene_fit ha) hy.det,congrArg (stretch _) (reconstruct_eq ha hy)⟩

theorem convergence_eight (h : Eight s) (a : ℕ → Scene) (ha : ∀ n, legal (a n))
    (hc : Tendsto (fun n => cost (image (a n)) (image s)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (a n).2.1 ≠ 0) ∧
    Tendsto (fun n => gauge s (a n)) atTop (𝓝 s) := by
  obtain ⟨p,j,hr⟩ := chart_of_eight h
  obtain ⟨hn,ht⟩ := pair_rigidity h.physical hr a ha hc
  have he : stretch (len s.2.1) (normalized s) = s := gauge_eq s (center_ne h) rfl
  have hg := ((stretch_smooth (len s.2.1)).continuous.continuousAt
    (x := normalized s)).tendsto.comp ht
  rw [he] at hg
  exact ⟨hn,hg⟩

theorem injective_eight (hs : Eight s) (a : ℝ → Scene) (ha : a 0 = s)
    (hv : ∀ᶠ t in 𝓝 0, legal (a t) ∧ len (a t).2.1 = len s.2.1)
    (v : Scene) (h : HasDerivAt a v 0) (hz : fderiv ℝ image s v = 0) : v = 0 := by
  obtain ⟨f,hf,he⟩ := calibrated_inverse hs
  have hi := ((image_smooth hs.physical).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h ha.symm
  rw [hz] at hi
  have hq := (hf.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi (by simp [ha])
  rw [map_zero] at hq
  refine h.unique (hq.congr_of_eventuallyEq ?_)
  have ht : Tendsto (image ∘ a) (𝓝 0) (𝓝 (image s)) := by
    simpa only [Function.comp_apply,ha] using hi.continuousAt.tendsto
  filter_upwards [hv,ht.eventually he] with t ht hu
  exact ((hu _ ht.1 rfl).2.trans (gauge_eq s (center_ne hs) ht.2)).symm

end OSG.Probe
