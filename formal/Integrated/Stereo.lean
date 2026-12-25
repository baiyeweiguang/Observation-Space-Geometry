import Integrated.Derivative
import Mathlib.Tactic.Positivity

/-! A concrete relative stereo chart. The fixed camera is none, free poses
are some i. A track path is a sequence of destinations, with a Boolean
that chooses reverse traversal of the canonically oriented edge.
The extra argument on a compiled ray permits an independent Cartesian
increment in scaled anchor coordinates after the global update. -/
namespace OSGProof
noncomputable section
open Matrix
abbrev Tri (T : Type) := Fin 3 → T
abbrev CamVar (I : Type) := I × Bool × Fin 3
abbrev PtVar (K : Type) := K × Fin 3
abbrev Pose (I : Type) := Option I
structure Scene (I K O : Type) where
  baseline : ℝ
  rot : Pose I → Matrix (Fin 3) (Fin 3) ℝ
  center : Pose I → Tri ℝ
  point : K → Tri ℝ
  anchor : K → Pose I
  track : O → K
  path : O → List (Pose I × Bool)
  obs : O → Tri ℝ

namespace Optics
variable {C P : Type} [Fintype C] [Fintype P]
abbrev V {C P : Type} [Fintype C] [Fintype P] := Tri (Term C P)
def liftR (v : Tri ℝ) : V (C:=C) (P:=P) := fun i => Term.lit (v i)
def act (a : Matrix (Fin 3) (Fin 3) ℝ) (v : V (C:=C) (P:=P)) : V (C:=C) (P:=P) :=
  fun i => Term.lit (a i 0)*v 0 + Term.lit (a i 1)*v 1 + Term.lit (a i 2)*v 2
def cross (a b : V (C:=C) (P:=P)) : V (C:=C) (P:=P) :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def scale (c : Term C P) (a : V (C:=C) (P:=P)) := fun i => c * a i
def denominator (a : V (C:=C) (P:=P)) : Term C P :=
  Term.lit 1 + Term.lit (1/4) * (a 0*a 0+a 1*a 1+a 2*a 2)
theorem cayley_positive (a : V (C:=C) (P:=P)) (z : State C P) :
    0 < (denominator a).val z := by
  change 0 < 1 + (1/4:ℝ) * ((a 0).val z*(a 0).val z+(a 1).val z*(a 1).val z+
    (a 2).val z*(a 2).val z)
  nlinarith [sq_nonneg ((a 0).val z),sq_nonneg ((a 1).val z),sq_nonneg ((a 2).val z)]
def turn (a v : V (C:=C) (P:=P)) : V (C:=C) (P:=P) :=
  let w := cross a v
  let inv := (denominator a).reciprocal fun z => (cayley_positive a z).ne'
  v + scale inv (w + scale (Term.lit (1/2)) (cross a w))
end Optics

namespace Scene
open Optics
variable {I K O : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
abbrev T (I K : Type) [Fintype I] [Fintype K] := Term (CamVar I) (PtVar K)
abbrev Z (I K : Type) := State (CamVar I) (PtVar K)
variable (G : Scene I K O)
def cam (i : Pose I) (rot : Bool) : Tri (T I K) :=
  match i with
  | none => liftR 0
  | some j => fun l => Term.camera (j,rot,l)
def dp (k : K) : Tri (T I K) := fun l => Term.point (k,l)
def initial (k : K) : Tri ℝ := G.rot (G.anchor k) *ᵥ (G.point k-G.center (G.anchor k))
def ray (k : K) : Tri (T I K) × T I K :=
  let i := G.anchor k
  let q := G.initial k
  let r := Term.lit (C:=CamVar I) (P:=PtVar K) (q 2)⁻¹
  let x := Term.lit (q 0)*r
  let y := Term.lit (q 1)*r
  let v := cross (cam i true) (liftR q) + act (G.rot i) (dp k - cam i false)
  (![x+r*(v 0-x*v 2),y+r*(v 1-y*v 2),Term.lit 1],r-r*r*v 2)

/-- The same edges serve both directions and all points. -/
def edge (i j : Pose I) : Matrix (Fin 3) (Fin 3) ℝ × Tri (T I K) × Tri (T I K) :=
  let a := G.rot j * (G.rot i)ᵀ
  let b := liftR (C:=CamVar I) (P:=PtVar K) (G.rot i *ᵥ (G.center j-G.center i))
  let w := cam (K:=K) i true
  let alpha := cam j true - act a w
  let beta := cross w b + act (G.rot i) (cam j false-cam i false)
  (a,alpha,b+beta)
/-- Freeze the global camera step before evaluating the conditional point pass. -/
def hold (atZ : Option (Z I K)) (a : T I K) : T I K :=
  match atZ with
  | none => a
  | some z => Term.lit (a.val z)

def travel (atZ : Option (Z I K)) (s : Pose I × Tri (T I K)) (dest : Pose I × Bool)
    (rho : T I K) : Pose I × Tri (T I K) :=
  let (i,q) := s
  let (j,back) := dest
  let (a,omega,b) := if back then G.edge j i else G.edge i j
  let w := fun l => hold atZ (omega l)
  let d := scale rho (fun l => hold atZ (b l))
  (j,if back then act aᵀ (turn (fun l => -(w l)) q) + d
     else turn w (act a (q-d)))

def observe (atZ : Option (Z I K)) (o : O) : Tri (T I K) × T I K :=
  let k := G.track o
  let (q,r) := G.ray k
  let rho := hold atZ r
  let u : Tri (T I K) := match atZ with
    | none => q
    | some z => fun l => Term.lit ((q l).val z) + dp k l
  let y := (G.path o).foldl (fun s e => G.travel atZ s e rho) (G.anchor k,u)
  (y.2,rho)

def model (atZ : Option (Z I K)) : Model (CamVar I) (PtVar K) (O × Fin 3) :=
  fun ob =>
    let (q,rho) := G.observe atZ ob.1
    let p := if ob.2 = 2 then q 0 - Term.lit G.baseline * rho else q ob.2
    ⟨p,q 2,rho,G.obs ob.1 ob.2⟩
end Scene
end
end OSGProof
