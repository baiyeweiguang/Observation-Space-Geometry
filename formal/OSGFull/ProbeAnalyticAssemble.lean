import OSGFull.ProbeAnalyticDecode
import OSGFull.ProbeWorldInverse
open Matrix Module ObsGeom OSG.Pose Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

set_option maxHeartbeats 300000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem analytic_cross {u v : X → V3} (hu : ContDiffAt ℝ ω u x) (hv : ContDiffAt ℝ ω v x) :
    ContDiffAt ℝ ω (fun z => u z ⨯₃ v z) x := by
  have h := contDiffAt_pi.mp hu
  have g := contDiffAt_pi.mp hv
  refine contDiffAt_pi.mpr fun k => ?_
  fin_cases k <;> simp [cross_apply] <;>
    repeat' first | exact h _ | exact g _ | apply ContDiffAt.sub | apply ContDiffAt.mul

theorem analytic_dot {u v : X → V3} (hu : ContDiffAt ℝ ω u x) (hv : ContDiffAt ℝ ω v x) :
    ContDiffAt ℝ ω (fun z => u z ⬝ᵥ v z) x := by
  have h := contDiffAt_pi.mp hu
  have g := contDiffAt_pi.mp hv
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

theorem analytic_ratio {u v B : X → V3} (hu : ContDiffAt ℝ ω u x) (hv : ContDiffAt ℝ ω v x)
    (hB : ContDiffAt ℝ ω B x) (hn : u x ⨯₃ v x ≠ 0) :
    ContDiffAt ℝ ω (fun z => ratio (u z) (v z) (B z)) x :=
  (analytic_dot (analytic_cross hB hv) (analytic_cross hu hv)).div
    (analytic_dot (analytic_cross hu hv) (analytic_cross hu hv)) (dot_nonzero3 _ hn).ne'

theorem analytic_unrotate {s : X → Scene} {u : X → V3} (hs : ContDiffAt ℝ ω s x)
    (hu : ContDiffAt ℝ ω u x) :
    ContDiffAt ℝ ω (fun z => (rotation (s z))ᵀ *ᵥ u z) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h (j) := contDiffAt_pi.mp (contDiffAt_pi.mp hs.fst j) i
  have g := contDiffAt_pi.mp hu
  simp only [mulVec,dotProduct,Fin.sum_univ_three,rotation,Matrix.transpose_apply,Matrix.of_apply]
  exact (((h 0).mul (g 0)).add ((h 1).mul (g 1))).add ((h 2).mul (g 2))

variable {C P : Type} [Fintype C] [Fintype P]

theorem joinBody_analytic {q : Parts C P} (hq : Separated q) (i : C) :
    ContDiffAt ℝ ω (fun z => joinBody z.1 (z.2.1 i)) q := by
  let x (z : Parts C P) := (z.2.1 i false).2.1
  let y (z : Parts C P) := back z.1 (z.2.1 i true).2.1
  let B (z : Parts C P) := z.1.2.1
  have hx : ContDiffAt ℝ ω x q := by unfold x; fun_prop
  have hy : ContDiffAt ℝ ω y q :=
    analytic_unrotate (x := q) (s := Prod.fst) (u := fun z : Parts C P => (z.2.1 i true).2.1) (by fun_prop) (by fun_prop)
  have hb : ContDiffAt ℝ ω B q := by unfold B; fun_prop
  have ha := analytic_ratio hx hy hb (hq.bodies i)
  have hc := analytic_ratio hy hx hb.neg (reverse_cross (hq.bodies i))
  apply ContDiffAt.prodMk
  · apply ContDiffAt.prodMk
    · change ContDiffAt ℝ ω (fun z : Parts C P => (z.2.1 i false).1) q
      fun_prop
    · exact ha.smul (show ContDiffAt ℝ ω (fun z : Parts C P => (z.2.1 i false).2) q by fun_prop)
  · refine contDiffAt_pi.mpr fun k => ?_
    exact (hc.smul (analytic_unrotate (x := q) (s := Prod.fst)
      (u := fun z : Parts C P => (z.2.1 i true).2.2 k) (by fun_prop) (by fun_prop))).add hb

theorem triangulate_analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {u v B : X → V3} (hu : ContDiffAt ℝ ω u x) (hv : ContDiffAt ℝ ω v x)
    (hB : ContDiffAt ℝ ω B x) (hn : u x ⨯₃ v x ≠ 0) :
    ContDiffAt ℝ ω (fun z => ratio (u z) (v z) (B z) • u z) x :=
  (analytic_ratio hu hv hB hn).smul hu

theorem joinLand_analytic {q : Parts C P} (hq : Separated q) (j : P) :
    ContDiffAt ℝ ω (fun z => joinLand z.1 (z.2.2 j)) q := by
  let x (z : Parts C P) := ray (z.2.2 j false)
  let y (z : Parts C P) := back z.1 (ray (z.2.2 j true))
  let B (z : Parts C P) := z.1.2.1
  have hx : ContDiffAt ℝ ω x q :=
    ray_analytic.contDiffAt.comp (f := fun z : Parts C P => z.2.2 j false) q (by fun_prop)
  have hy : ContDiffAt ℝ ω y q :=
    analytic_unrotate (x := q) (s := Prod.fst) (u := fun z => ray (z.2.2 j true))
      (by fun_prop) (ray_analytic.contDiffAt.comp (f := fun z : Parts C P => z.2.2 j true) q
        (by fun_prop))
  have hb : ContDiffAt ℝ ω B q := by unfold B; fun_prop
  have hn : x q ⨯₃ y q ≠ 0 := hq.lands j
  change ContDiffAt ℝ ω (fun z => ratio (x z) (y z) (B z) • x z) q
  exact triangulate_analytic hx hy hb hn

theorem assemble_analytic {q : Parts C P} (hq : Separated q) :
    ContDiffAt ℝ ω assemble q :=
  ContDiffAt.prodMk (show ContDiffAt ℝ ω Prod.fst q by fun_prop)
    ((contDiffAt_pi.mpr (joinBody_analytic hq)).prodMk (contDiffAt_pi.mpr (joinLand_analytic hq)))

theorem parts_analytic_inverse {s : World C P} (hs : Test s) :
    ∃ f : Measurements C P → Parts C P, ContDiffAt ℝ ω f (observe s) ∧
      f (observe s) = parts s ∧
      ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
        t.1.2.1 ≠ 0 ∧ (∀ i b, pieceScales s t i b ≠ 0) ∧ f y = scaledParts s t := by
  obtain ⟨f,hf,he⟩ := calibrated_analytic_inverse hs.refs
  choose g hg hk using fun i b => calibrated_analytic_inverse (hs.links i b)
  have hf' : ContDiffAt ℝ ω (readParts (P := P) f g) (observe s) := by
    refine ContDiffAt.prodMk (hf.comp (f := Prod.fst) _ (by fun_prop)) (ContDiffAt.prodMk ?_ ?_)
    · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b => ?_
      exact (hg i b).comp (f := fun y : Measurements C P => y.2.1 i b) _ (by fun_prop)
    · change ContDiffAt ℝ ω (fun y : Measurements C P => y.2.2) (observe s)
      fun_prop
  have h₀ := (show Tendsto Prod.fst (𝓝 (observe s)) (𝓝 (image s.1)) from
    continuous_fst.continuousAt).eventually he
  have h₁ : ∀ᶠ y in 𝓝 (observe s), ∀ i b, ∀ t, legal t → image t = y.2.1 i b →
      t.2.1 ≠ 0 ∧ g i b (y.2.1 i b) = gauge ((parts s).2.1 i b) t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    have hc : Continuous (fun y : Measurements C P => y.2.1 i b) := by fun_prop
    exact (hc.continuousAt (x := observe s)).tendsto.eventually (hk i b)
  have hh : ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
      t.1.2.1 ≠ 0 ∧ (∀ i b, pieceScales s t i b ≠ 0) ∧ readParts f g y = scaledParts s t := by
    filter_upwards [h₀,h₁] with y hy hy' t ht heq
    subst y
    obtain ⟨hn,hm⟩ := hy t.1 ht.refs rfl
    have ho (i b) := hy' i b _ (ht.links i b) rfl
    refine ⟨hn,fun i b => (amount_pos (hs.links i b) (ho i b).1).ne',
      Prod.ext (hm.trans (gauge_stretch _ _)) (Prod.ext ?_ rfl)⟩
    exact funext fun i => funext fun b => (ho i b).2.trans (gauge_stretch _ _)
  exact ⟨_,hf',((hh.self_of_nhds s hs.physical rfl).2.2).trans (scaled_self hs),hh⟩

theorem world_analytic_inverse {s : World C P} (hs : Test s) :
    ∃ f : Measurements C P → World C P, ContDiffAt ℝ ω f (observe s) ∧
      f (observe s) = s ∧
      ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
        t.1.2.1 ≠ 0 ∧ f y = fixGauge s t := by
  obtain ⟨g,hg,he,hl⟩ := parts_analytic_inverse hs
  have ha : Separated (g (observe s)) := he.symm ▸ target_separated hs
  have hv : ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
      t.1.2.1 ≠ 0 ∧ (assemble ∘ g) y = fixGauge s t := by
    filter_upwards [hl,hg.continuousAt.tendsto.eventually (separated_near ha)]
      with y hy hn t ht eq
    obtain ⟨h₁,h₂,h₃⟩ := hy _ ht eq
    rw [Function.comp_apply,h₃]
    exact ⟨h₁,assemble_scaled ht h₂ (h₃ ▸ hn)⟩
  exact ⟨_,(assemble_analytic ha).comp (observe s) hg,
    (hv.self_of_nhds s hs.physical rfl).2.trans (fixed_target hs rfl),hv⟩

end OSG.Probe
