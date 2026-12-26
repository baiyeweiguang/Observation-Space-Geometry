import OSGFull.LocalTemplate
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
namespace OSG.LocalFamily

abbrev Triple (K : Type) := Fin 3 → K
abbrev Quad (K : Type) := Fin 4 → Triple K

def scalar3 {K : Type} [CommRing K] (a b : Triple K) : K :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def shapeDiff {K : Type} [CommRing K] (p v : Quad K) : Fin 6 → K :=
  let a := p 1 - p 0
  let b := p 2 - p 0
  let c := p 3 - p 0
  let x := v 1 - v 0
  let y := v 2 - v 0
  let z := v 3 - v 0
  ![scalar3 x a + scalar3 a x, scalar3 x b + scalar3 a y, scalar3 y b + scalar3 b y,
    scalar3 x c + scalar3 a z, scalar3 y c + scalar3 b z,
    scalar3 ((x ⨯₃ b) + (a ⨯₃ y)) c + scalar3 (a ⨯₃ b) z]

def pointZ : Point Unit → Triple ℤ :=
  Sum.elim ![![1,0,4],![0,1,5],![-1,-1,6],![2,2,7]] (fun _ => ![-2,-1,5])

def shiftZ : Camera Unit → Triple ℤ :=
  Sum.elim ![![0,0,0],![-1,0,0],![0,-1,0]] (fun _ => ![-1,-1,-1])

abbrev Block := Cell Unit Unit
abbrev EqIndex (g : Block) := Fin (width g) × Fin 2 × Fin 6

def sceneZ (r : Row Unit Unit) (i : Fin 3) : Quad ℤ :=
  fun j => pointZ (pointLabel r.1 r.2 j) + shiftZ (cameraLabel r.1 r.2 i)

def impulse (g : Block) (t : Fin (width g)) (c : Aux g) (u : Index) (k : Fin 2) : ℤ :=
  if c.2 = (0,0) ∧ tile ⟨g,t⟩ u k = coord g c.1 then 1 else 0

def moveZ (g : Block) (t : Fin (width g)) (c : Aux g) (i : Fin 3) : Quad ℤ :=
  fun j =>
    let p := sceneZ ⟨g,t⟩ i j
    let u := impulse g t c (i,j)
    (if (t,i,j) = c then p else 0) + p 2 • ![u 0,u 1,0]

def coeffZ (g : Block) (r : EqIndex g) (c : Aux g) : ℤ :=
  let val := fun i => shapeDiff (sceneZ ⟨g,r.1⟩ i) (moveZ g r.1 c i) r.2.2
  val 0 - val r.2.1.succ

def areaZ (r : Row Unit Unit) : ℤ :=
  let p := sceneZ r 0
  let a := p 1 - p 0
  let b := p 2 - p 0
  scalar3 a a * scalar3 b b - scalar3 a b ^ 2

def foldZ {n : ℕ} (f : Fin n → ℤ) : ℤ := Fin.foldr n (fun i y => f i + y) 0

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := Fin.foldr n (fun i y => f i && y) true

def verify (g : Block) (B : Aux g → EqIndex g → ℤ) (d : ℤ) : Bool :=
  allFin fun i => allFin fun j => allFin fun k =>
  allFin fun a => allFin fun b => allFin fun c =>
    (foldZ fun x => foldZ fun y => foldZ fun z =>
      B (i,j,k) (x,y,z) * coeffZ g (x,y,z) (a,b,c)) ==
      (if (i,j,k) = (a,b,c) then d else 0)

end OSG.LocalFamily
