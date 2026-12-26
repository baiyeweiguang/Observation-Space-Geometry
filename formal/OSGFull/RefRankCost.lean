import OSGFull.RefRankProposition
import OSGFull.LocalChartAt
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.RefRank

abbrev Params (K : Type) := K × DOF → ℝ
abbrev Points (P : Type) := P × Axis → ℝ
abbrev Data (K P : Type) := P × K × Fin 2 → ℝ

variable {K P : Type}

def velocity (x : Params K) (i : K) : V3 := fun j => x (i,0,j)
def angular (x : Params K) (i : K) : V3 := fun j => x (i,1,j)

def cameraRot (s : Scene K P) (x : Params K) (i : K) :=
  Pose.rot (-(angular x i)) 1 * orientation s i

def cameraCenter (s : Scene K P) (x : Params K) (i : K) :=
  s.2.1 i - (orientation s i)ᵀ *ᵥ velocity x i

def cameraVector (s : Scene K P) (x : Params K) (i : K) (X : V3) :=
  cameraRot s x i *ᵥ (X - cameraCenter s x i)

def projection (q : V3) (k : Fin 2) := q k.castSucc / q 2

def initial (s : Scene K P) : Points P := fun r => s.2.2 r.1 r.2

def residual (s : Scene K P) (x : Params K) (a : P) (X : V3) (i : K) (k : Fin 2) :=
  projection (cameraVector s x i X) k - projection (sight s a i) k

def errors (s : Scene K P) (x : Params K) (Z : Points P) : Data K P :=
  fun r => residual s x r.1 (fun j => Z (r.1,j)) r.2.1 r.2.2

def pointLoss [Fintype K] (s : Scene K P) (x : Params K) (a : P) (X : V3) :=
  ∑ i, ∑ k, (residual s x a X i k)^2 / 2

def loss [Fintype K] [Fintype P] (s : Scene K P) (x : Params K) (Z : Points P) :=
  ∑ a, pointLoss s x a (fun j => Z (a,j))

theorem camera_proper (s : Scene K P) (x : Params K) (i : K) :
    Proper (cameraRot s x i) :=
  proper_product (Pose.rot_proper _ _) (calibrated s i)

theorem rot_origin (s : Scene K P) (i : K) : cameraRot s 0 i = orientation s i := by
  rw [cameraRot,show angular (0 : Params K) i = 0 from rfl,neg_zero,
    LocalFamily.no_rotation,Matrix.one_mul]

theorem center_origin (s : Scene K P) (i : K) : cameraCenter s 0 i = s.2.1 i := by
  rw [cameraCenter,show velocity (0 : Params K) i = 0 from rfl,mulVec_zero,sub_zero]

theorem vector_origin (s : Scene K P) (a : P) (i : K) :
    cameraVector s 0 i (s.2.2 a) = sight s a i := by
  rw [cameraVector,rot_origin,center_origin,sight]

theorem errors_origin (s : Scene K P) : errors s 0 (initial s) = 0 := by
  funext r
  simp [errors,residual,initial,vector_origin]

theorem loss_sq [Fintype K] [Fintype P] (s : Scene K P) (x : Params K) (z : Points P) :
    loss s x z = ∑ i, (errors s x z i)^2 / 2 := by
  simp only [Fintype.sum_prod_type,loss,pointLoss,errors]

theorem loss_origin [Fintype K] [Fintype P] (s : Scene K P) :
    loss s 0 (initial s) = 0 := by
  simp [loss_sq,errors_origin]

theorem loss_nonneg [Fintype K] [Fintype P] (s : Scene K P) (x : Params K) (z : Points P) :
    0 ≤ loss s x z := by
  rw [loss_sq]
  positivity

end OSG.RefRank
