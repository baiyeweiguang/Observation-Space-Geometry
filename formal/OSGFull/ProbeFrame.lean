import OSGFull.ProbeRigidity
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Camera := M3 × V3
def camera (s : Scene) : Camera := (rotation s,s.2.1)
def view (a : Camera) (X : V3) := a.1 *ᵥ (X - a.2)
def pairView (a b : Camera) (X : Tracks) : Image :=
  fun i side => pixel (view (if side then b else a) (X i))

def pairScene (a b : Camera) (X : Tracks) : Scene :=
  (fun j k => (b.1 * a.1ᵀ) j k,view a b.2,fun i => view a (X i))

structure Seen (a b : Camera) (X : Tracks) : Prop where
  firstRot : Proper a.1
  secondRot : Proper b.1
  firstDepth : ∀ i, 0 < view a (X i) 2
  secondDepth : ∀ i, 0 < view b (X i) 2

theorem second_view {a : Camera} (ha : Proper a.1) (b : Camera) (X : Tracks) (i : Fin 8) :
    second (pairScene a b X) i = view b (X i) := by
  change (b.1 * a.1ᵀ) *ᵥ (a.1 *ᵥ (X i-a.2)-a.1 *ᵥ (b.2-a.2)) = _
  rw [← mulVec_sub,sub_sub_sub_cancel_right,← mulVec_mulVec,mulVec_mulVec _ a.1ᵀ,
    ha.1,one_mulVec]
  rfl

theorem pair_image {a : Camera} (ha : Proper a.1) (b : Camera) (X : Tracks) :
    image (pairScene a b X) = pairView a b X := by
  funext i t
  cases t
  · rfl
  · exact congrArg pixel (second_view ha b X i)

theorem Seen.legal_pair {a b : Camera} {X : Tracks} (h : Seen a b X) :
    legal (pairScene a b X) := by
  refine ⟨Pose.product _ _ h.secondRot (proper_transpose h.firstRot),h.firstDepth,fun j => ?_⟩
  rw [second_view h.firstRot]
  exact h.secondDepth j

theorem two_frames {a : Camera} (ha : Proper a.1) (b : Camera) (x : V3) :
    (b.1 * a.1ᵀ) *ᵥ (view a x - view a b.2) = view b x :=
  second_view ha b (fun _ => x) 0

variable {C P : Type}

/-- In arbitrary world coordinates, the first reference is a, the second
    is camera w.1, and the remaining cameras are camera (w.2.1 i).1. -/
def inFrame (a : Camera) (w : World C P) : World C P :=
  (pairScene a (camera w.1) w.1.2.2,
    fun i => (pairScene a (camera (w.2.1 i).1) (w.2.1 i).1.2.2,
      fun k => view a ((w.2.1 i).2 k)),fun j => view a (w.2.2 j))

def refAt (a : Camera) (w : World C P) (b : Bool) := if b then camera w.1 else a
def privateAt (w : World C P) (i : C) (b : Bool) :=
  if b then (w.2.1 i).2 else (w.2.1 i).1.2.2

def direct (a : Camera) (w : World C P) : Measurements C P :=
  (pairView a (camera w.1) w.1.2.2,
    fun i b => pairView (refAt a w b) (camera (w.2.1 i).1) (privateAt w i b),
    fun j b => pixel (view (refAt a w b) (w.2.2 j)))

structure Admissible (a : Camera) (w : World C P) : Prop where
  reference : Seen a (camera w.1) w.1.2.2
  attached : ∀ i b, Seen (refAt a w b) (camera (w.2.1 i).1) (privateAt w i b)
  front : ∀ j b, 0 < view (refAt a w b) (w.2.2 j) 2

theorem side_inFrame {a : Camera} (ha : Proper a.1) (w : World C P) (i : C) (b : Bool) :
    (parts (inFrame a w)).2.1 i b =
      pairScene (refAt a w b) (camera (w.2.1 i).1) (privateAt w i b) := by
  cases b
  · rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j k
    change ((rotation (w.2.1 i).1 * a.1ᵀ) * (rotation w.1 * a.1ᵀ)ᵀ) j k =
      (rotation (w.2.1 i).1 * (rotation w.1)ᵀ) j k
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc a.1ᵀ,
        ha.1,Matrix.one_mul]
  · exact two_frames ha (camera w.1) (w.2.1 i).1.2.1
  · exact funext fun k => two_frames ha (camera w.1) ((w.2.1 i).2 k)

theorem physical_frame {a : Camera} {w : World C P} (h : Admissible a w) :
    Physical (inFrame a w) := by
  refine ⟨h.reference.legal_pair,fun i b => ?_,fun j => ⟨h.front j false,?_⟩⟩
  · rw [side_inFrame h.reference.firstRot]
    exact (h.attached i b).legal_pair
  · change 0 < (((camera w.1).1 * a.1ᵀ) *ᵥ (view a (w.2.2 j)-view a (camera w.1).2)) 2
    rw [two_frames h.reference.firstRot (camera w.1)]
    exact h.front j true

theorem observe_frame {a : Camera} {w : World C P} (h : Admissible a w) :
    observe (inFrame a w) = direct a w := by
  refine Prod.ext (pair_image h.reference.firstRot _ _) (Prod.ext ?_ ?_)
  · funext i b
    change image ((parts (inFrame a w)).2.1 i b) = _
    rw [side_inFrame h.reference.firstRot]
    exact pair_image (h.attached i b).firstRot _ _
  · funext j b
    cases b
    · rfl
    · exact congrArg pixel (two_frames h.reference.firstRot (camera w.1) (w.2.2 j))

end OSG.Probe
