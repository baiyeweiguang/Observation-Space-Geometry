import OSGFull.NormalAttained
import OSGFull.RefRankLocalize
import OSGFull.RefRankPositive
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

def profile (s : Scene K P) (x : Params K) := sInf (loss s x '' {z | valid s x z})

theorem profile_le {x : Params K} {y : Points P} (hy : valid s x y) :
    profile s x ≤ loss s x y := by
  have hb : BddBelow (loss s x '' {z | valid s x z}) := by
    use 0
    rintro _ ⟨z,_,rfl⟩
    exact loss_nonneg _ _ _
  exact csInf_le hb ⟨y,hy,rfl⟩

theorem partial_continuity {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (F : A → B → ℝ) (x : A) (y : B)
    (hc : ContinuousAt (fun p : A × B => F p.1 p.2) (x,y)) :
    ContinuousAt (fun u => F u y) x ∧ ContinuousAt (F x) y :=
  ⟨hc.comp (f := fun u => (u,y)) (continuousAt_id.prodMk_nhds continuousAt_const),
    hc.comp (f := fun v => (x,v)) (continuousAt_const.prodMk_nhds continuousAt_id)⟩

theorem profile_local (hs : visible s)
    (ht : ∀ a, ∃ i j, (s.2.2 a - s.2.1 i) ⨯₃ (s.2.2 a - s.2.1 j) ≠ 0)
    {V : Set (Points P)} (hV : V ∈ 𝓝 (initial s)) :
    ∀ᶠ x in 𝓝 (0:Params K), ∃ z ∈ V, valid s x z ∧ IsLocalMin (loss s x) z ∧
      profile s x = loss s x z := by
  have ha := (partial_continuity (loss s) 0 (initial s) (loss_smooth hs).continuousAt).1.tendsto
  rw [loss_origin] at ha
  have hc : ∀ x z, valid s x z → ContinuousAt (loss s x) z := fun x z h =>
    (partial_continuity (loss s) x z (loss_smooth_at h).continuousAt).2
  exact localized (loss s) (valid s) 0 (initial s) (valid_near hs) hc ha
    (fun _ h => localize hs ht h) hV

end OSG.RefRank
