import OSGFull.ProbeWorld
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

def amount (s t : Scene) := len s.2.1 * (len t.2.1)⁻¹

theorem amount_pos {s t : Scene} (hs : Eight s) (ht : t.2.1 ≠ 0) : 0 < amount s t :=
  mul_pos (len_pos (center_ne hs)) (inv_pos.mpr (len_pos ht))

theorem amount_self {s : Scene} (h : Eight s) : amount s s = 1 :=
  mul_inv_cancel₀ (len_pos (center_ne h)).ne'

theorem gauge_stretch (s t : Scene) : gauge s t = stretch (amount s t) t := by
  simp [gauge,normalized,stretch,dir,amount,smul_smul]
  rfl

variable {C P : Type}

def pieceScales (s t : World C P) (i : C) (b : Bool) :=
  amount ((parts s).2.1 i b) ((parts t).2.1 i b)

def scaledParts (s t : World C P) : Parts C P :=
  (stretch (amount s.1 t.1) t.1,
   fun i b => stretch (pieceScales s t i b) ((parts t).2.1 i b),(parts t).2.2)

def readParts (f : Image → Scene) (g : C → Bool → Image → Scene)
    (y : Measurements C P) : Parts C P :=
  (f y.1,fun i b => g i b (y.2.1 i b),y.2.2)

theorem scaled_self {s : World C P} (h : Test s) : scaledParts s s = parts s := by
  have e (i : C) (b) : pieceScales s s i b = 1 := amount_self (h.links i b)
  have r (a : Scene) : stretch 1 a = a := by simp [stretch]
  simp only [scaledParts,e,amount_self h.refs,r]
  rfl

variable [Fintype C] [Fintype P]

theorem parts_inverse {s : World C P} (hs : Test s) :
    ∃ f : Measurements C P → Parts C P, ContDiffAt ℝ 1 f (observe s) ∧
      f (observe s) = parts s ∧
      ∀ᶠ y in 𝓝 (observe s), ∀ t, Physical t → observe t = y →
        t.1.2.1 ≠ 0 ∧ (∀ i b, pieceScales s t i b ≠ 0) ∧ f y = scaledParts s t := by
  obtain ⟨f,hf,he⟩ := calibrated_inverse hs.refs
  choose g hg hk using fun i b => calibrated_inverse (hs.links i b)
  have hf' : ContDiffAt ℝ 1 (readParts (P := P) f g) (observe s) := by
    refine ContDiffAt.prodMk (hf.comp (f := Prod.fst) _ (by fun_prop)) (ContDiffAt.prodMk ?_ ?_)
    · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun b => ?_
      exact (hg i b).comp (f := fun y : Measurements C P => y.2.1 i b) _ (by fun_prop)
    · change ContDiffAt ℝ 1 (fun y : Measurements C P => y.2.2) (observe s)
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

end OSG.Probe
