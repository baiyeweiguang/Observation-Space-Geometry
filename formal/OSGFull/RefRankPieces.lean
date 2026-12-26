import OSGFull.RefRankLocalize
import OSGFull.NormalInverse
import OSGFull.TrainLatent
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

def pack (x : Train.Pose K) : Params K := fun ij => x ij.1 ij.2

def repeated (K : Type) (v : Train.Camera) : Params K := fun ij => v ij.2

def piece (s : Scene K P) (i : K) (p : Train.Camera × Points P) :=
  ∑ a : P, ∑ j : Fin 2, (errors s (repeated K p.1) p.2 (a,i,j)) ^ 2 / 2

theorem piece_sum (s : Scene K P) (x : Train.Pose K) (z : Points P) :
    loss s (pack x) z = ∑ i, piece s i (x i,z) := by
  unfold loss pointLoss
  rw [Finset.sum_comm]
  rfl

theorem piece_smooth (hs : visible s) (i : K) : Smooth (piece s i) (0,initial s) := by
  let g := fun p : Train.Camera × Points P => (repeated K p.1,p.2)
  have hg : ContDiff ℝ ω g := by unfold g repeated; fun_prop
  have ht : Tendsto g (𝓝 (0,initial s)) (𝓝 (0,initial s)) := hg.continuous.tendsto _
  filter_upwards [ht.eventually (valid_near hs)] with p hp
  have he := (errors_smooth hp).comp p (f := g) hg.contDiffAt
  have h : ContDiffAt ℝ ω (piece s i) p := by
    unfold piece
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun j _ =>
      ((contDiffAt_pi.mp he (a,i,j)).pow 2).div_const 2
  exact h.of_le le_top

theorem pack_smooth : ContDiff ℝ ω (pack (K := K)) := by unfold pack; fun_prop

end OSG.RefRank
