import OSGFull.ProbeJunction
open Matrix Module ObsGeom Filter
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev Tracks := Fin 8 → V3
abbrev LandObs := Bool → Fin 2 → ℝ
abbrev Body := Scene × Tracks
abbrev World (C P : Type) := Scene × (C → Body) × (P → V3)
abbrev Measurements (C P : Type) := Image × (C → Bool → Image) × (P → LandObs)
abbrev Parts (C P : Type) := Scene × (C → Bool → Scene) × (P → LandObs)

/-- All centers and private points are expressed in the first reference
    frame. Each Body consists of one boundary camera, its first eight
    private points (in Scene), and its second eight private points. -/
def partner (r : Scene) (w : Body) : Scene :=
  (fun i j => (rotation w.1 * (rotation r)ᵀ) i j,
   rotation r *ᵥ (w.1.2.1 - r.2.1),
   fun j => rotation r *ᵥ (w.2 j - r.2.1))

def side (r : Scene) (w : Body) (b : Bool) := if b then partner r w else w.1

def landmark (r : Scene) (x : V3) : LandObs :=
  fun b => pixel (if b then rotation r *ᵥ (x-r.2.1) else x)

variable {C P : Type}

def parts (s : World C P) : Parts C P :=
  (s.1,fun i => side s.1 (s.2.1 i),fun j => landmark s.1 (s.2.2 j))

def observe (s : World C P) : Measurements C P :=
  (image s.1,fun i b => image ((parts s).2.1 i b),(parts s).2.2)

def inFront (r : Scene) (x : V3) := 0 < x 2 ∧ 0 < (rotation r *ᵥ (x-r.2.1)) 2

structure Physical (s : World C P) : Prop where
  refs : legal s.1
  links : ∀ i b, legal ((parts s).2.1 i b)
  points : ∀ j, inFront s.1 (s.2.2 j)

structure Test (s : World C P) : Prop where
  refs : Eight s.1
  links : ∀ i b, Eight ((parts s).2.1 i b)
  points : ∀ j, inFront s.1 (s.2.2 j)
  centers_off : ∀ i, (s.2.1 i).1.2.1 ⨯₃ ((s.2.1 i).1.2.1 - s.1.2.1) ≠ 0
  points_off : ∀ j, s.2.2 j ⨯₃ (s.2.2 j - s.1.2.1) ≠ 0

theorem Test.physical {s : World C P} (h : Test s) : Physical s :=
  ⟨h.refs.physical,fun i b => (h.links i b).physical,h.points⟩

theorem partner_view (r : Scene) (w : Body) (h : Proper (rotation r)) (j : Fin 8) :
    second (partner r w) j = rotation w.1 *ᵥ (w.2 j - w.1.2.1) := by
  change (rotation w.1 * (rotation r)ᵀ) *ᵥ (rotation r *ᵥ (w.2 j-r.2.1) -
    rotation r *ᵥ (w.1.2.1-r.2.1)) = _
  rw [← mulVec_sub,sub_sub_sub_cancel_right,← mulVec_mulVec,mulVec_mulVec _ (rotation r)ᵀ,
    h.1,one_mulVec]

def back (r : Scene) (x : V3) := (rotation r)ᵀ *ᵥ x

def bodyOK (r : Scene) (h : Bool → Scene) :=
  (h false).2.1 ⨯₃ back r (h true).2.1 ≠ 0

def landOK (r : Scene) (l : LandObs) :=
  ray (l false) ⨯₃ back r (ray (l true)) ≠ 0

structure Separated (q : Parts C P) : Prop where
  bodies : ∀ i, bodyOK q.1 (q.2.1 i)
  lands : ∀ j, landOK q.1 (q.2.2 j)

def joinBody (r : Scene) (h : Bool → Scene) : Body :=
  let x := (h false).2.1
  let y := back r (h true).2.1
  (stretch (ratio x y r.2.1) (h false),
   fun k => ratio y x (-r.2.1) • back r ((h true).2.2 k) + r.2.1)

def joinLand (r : Scene) (l : LandObs) : V3 :=
  ratio (ray (l false)) (back r (ray (l true))) r.2.1 • ray (l false)

def assemble (q : Parts C P) : World C P :=
  (q.1,fun i => joinBody q.1 (q.2.1 i),fun j => joinLand q.1 (q.2.2 j))

def commonScale (c : ℝ) (s : World C P) : World C P :=
  (stretch c s.1,fun i => (stretch c (s.2.1 i).1,c • (s.2.1 i).2),c • s.2.2)

theorem common_one (s : World C P) : commonScale 1 s = s := by
  simp [commonScale,stretch]

end OSG.Probe
