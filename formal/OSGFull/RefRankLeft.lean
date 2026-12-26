import OSGFull.RefRankComplete
open Matrix ObsGeom Filter Module Set Metric OSG.Normal
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank
variable {K P : Type} [Fintype K] [Fintype P] {s : Scene K P}

variable {J : Type} [DecidableEq K] [DecidableEq P]

def mixedLeft (s : Scene K P) (x : Params K) (w : Points P) (i : K) :
    Matrix (P × Axis) DOF ℝ := Matrix.of fun a d =>
      second (joint s) (x,w) (0,Pi.single a 1) (basisVector i d,0)

def pointResponse (u : J → K) (z : Params K → Points P) (x : Params K) :
    Matrix (P × Axis) (J × DOF) ℝ :=
  Matrix.of fun a j => fderiv ℝ z x (basisVector (u j.1) j.2) a

theorem mixedLeft_pair (s : Scene K P) (x : Params K) (w : Points P) (i : K)
    (d : DOF) (v : Points P) :
    second (joint s) (x,w) (0,v) (basisVector i d,0) = (mixedLeft s x w i).col d ⬝ᵥ v := by
  let T := ((fderiv ℝ (fderiv ℝ (joint s)) (x,w)).flip (basisVector i d,0)).comp
    (ContinuousLinearMap.inr ℝ (Params K) (Points P))
  change T v = ∑ a, T (Pi.single a 1) * v a
  have h : v = ∑ a, v a • (Pi.single a 1 : Points P) := by
    ext b
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    T v = T (∑ a, v a • (Pi.single a 1 : Points P)) := congrArg T h
    _ = _ := by simp [map_sum,map_smul,mul_comm]

end OSG.RefRank
