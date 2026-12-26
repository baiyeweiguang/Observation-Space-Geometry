import OSGFull.RelativePath
import Integrated.Loop
open Matrix ObsGeom OSGProof OSGProof.Optics OSGProof.Scene
noncomputable section
namespace OSG.Guard
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I]

set_option maxHeartbeats 2200000 in
theorem cay_eq (w x : V3) : cay w x = OSG.Pose.rot w 1 *ᵥ x := by
  have h := den_ne w
  have hL := OSG.Pose.left_unit w 1
  apply Matrix.mulVec_injective_of_isUnit hL
  rw [OSG.Pose.rot,Matrix.mulVec_mulVec _ (OSG.Pose.left w 1),
    Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hL)]
  funext i
  fin_cases i <;> simp [OSG.Pose.left,OSG.Pose.skew,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    cay_coord,wedge,Matrix.one_apply] <;> field_simp <;> unfold den <;> ring

variable (G : Scene I K O)
def oriented := ∀ i, Proper (G.rot i)

theorem edge (h : oriented G) (z : Z I K) (i j : OSGProof.Pose I) :
    ∃ R : M3, Proper R ∧ ∀ x y, G.F z i j x - G.F z i j y = R *ᵥ (x-y) := by
  let a := G.edge i j
  let w := readV a.2.1 z
  have ha : Proper a.1 := OSG.Pose.product _ _ (h j) (proper_transpose (h i))
  refine ⟨_,OSG.Pose.product _ _ (OSG.Pose.rot_proper w 1) ha,fun x y => ?_⟩
  change cay w (a.1 *ᵥ (x-readV a.2.2 z))-cay w (a.1 *ᵥ (y-readV a.2.2 z)) = _
  rw [cay_eq,cay_eq,← mulVec_sub,← mulVec_sub,sub_sub_sub_cancel_right,mulVec_mulVec]

theorem route (h : oriented G) (z : Z I K) (L : Route I) :
    ∃ R : M3, Proper R ∧ ∀ x y, G.frame z L x - G.frame z L y = R *ᵥ (x-y) := by
  induction L with
  | nil => exact ⟨1,by simp [Proper],fun x y => (one_mulVec _).symm⟩
  | cons e L ih =>
    obtain ⟨A,ha,he⟩ := ih
    obtain ⟨B,hb,hb'⟩ := edge G h z e.1 e.2
    refine ⟨_,OSG.Pose.product A B ha hb,fun x y => ?_⟩
    rw [Scene.frame,Scene.frame,he,hb',mulVec_mulVec]

theorem proper_axes (h : oriented G) (z : Z I K) (L : Route I) : Proper (G.axes z L) := by
  obtain ⟨R,hr,he⟩ := route G h z L
  have hh : G.axes z L = R := by
    ext i j
    change (G.frame z L (Pi.single j 1)-G.frame z L 0) i = _
    rw [he,sub_zero,mulVec_single_one,col_apply]
  rwa [hh]

theorem proper_scene [DecidableEq K] (h : oriented G) (T : Scene.Tree I) (z p : Z I K) :
    oriented (G.assemble T z p) := fun i => proper_axes G h z (T i)
end OSG.Guard
