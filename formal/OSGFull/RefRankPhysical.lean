import OSGFull.RefRankProfile
import OSGFull.RefRankPieces
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

def physical (s : Scene K P) (x : Train.Pose K) := profile s (pack x)

variable [DecidableEq K] [DecidableEq P]
theorem physical_smooth (hs : visible s) (he : Exact (orientation s) (sight s)) :
    Smooth (physical s) 0 :=
  (profile_smooth hs he).comp (f := pack) (a := (0 : Train.Pose K))
    (Eventually.of_forall fun _ => pack_smooth.contDiffAt.of_le le_top)

theorem physical_min (hs : visible s) (he : Exact (orientation s) (sight s)) :
    IsLocalMin (physical s) 0 := by
  have ht : Tendsto (pack (K := K)) (𝓝 0) (𝓝 0) := pack_smooth.continuous.tendsto _
  exact ht.eventually (profile_min hs he)

theorem physical_selection (hs : visible s) (he : Exact (orientation s) (sight s)) :
    ∃ z : Train.Pose K → Points P, z 0 = initial s ∧ Smooth z 0 ∧
      ∀ᶠ x in 𝓝 0, physical s x = ∑ i, piece s i (x i,z x) := by
  obtain ⟨z,hz,hz',hm⟩ := solution hs he
  have ht : Tendsto (pack (K := K)) (𝓝 0) (𝓝 0) := pack_smooth.continuous.tendsto _
  refine ⟨z ∘ pack,hz,hz'.comp (f := pack) (a := (0 : Train.Pose K))
    (Eventually.of_forall fun _ => pack_smooth.contDiffAt.of_le le_top),?_⟩
  filter_upwards [ht.eventually hm] with x hx
  exact hx.2.2.trans (piece_sum s x _)

omit [DecidableEq K] [DecidableEq P] in
theorem physical_major (hs : visible s) :
    ∀ᶠ b : Train.Pose K × Points P in 𝓝 (0,initial s),
      physical s b.1 ≤ ∑ i, piece s i (b.1 i,b.2) := by
  have ht : Tendsto (fun b : Train.Pose K × Points P => (pack b.1,b.2))
      (𝓝 (0,initial s)) (𝓝 (0,initial s)) :=
    (pack_smooth.continuous.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  filter_upwards [ht.eventually (valid_near hs)] with b hb
  rw [← piece_sum]
  exact profile_le hb

omit [DecidableEq K] [DecidableEq P] in
theorem point_dim (P : Type) [Fintype P] :
    finrank ℝ (Points P) = 3 * Fintype.card P := by
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,mul_comm]

end OSG.RefRank
