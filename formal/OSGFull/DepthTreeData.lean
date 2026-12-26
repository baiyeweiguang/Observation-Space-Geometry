import OSGFull.DepthSOExtension
open Matrix OSG.DepthRing
noncomputable section
namespace OSG.DepthTree

abbrev Vec (B : Type) := Fin 3 → B
abbrev Edge (L K : Type) := L ⊕ K
abbrev Slot (E L K : Type) := E ⊕ Edge L K

/-- Camera and track links connect the respective fibers. Connectivity
suffices, so redundant links are allowed as well as a spanning tree. -/
structure Network (I J E L K : Type) where
  cam : E → I
  obj : E → J
  src : Edge L K → E
  dst : Edge L K → E
  obsCam : Function.Surjective cam
  obsObj : Function.Surjective obj
  sameCam : ∀ l, cam (src (.inl l)) = cam (dst (.inl l))
  sameObj : ∀ k, obj (src (.inr k)) = obj (dst (.inr k))
  linkCam : ∀ e f, cam e = cam f →
    Relation.EqvGen (fun u v => ∃ l, src (.inl l)=u ∧ dst (.inl l)=v) e f
  linkObj : ∀ e f, obj e = obj f →
    Relation.EqvGen (fun u v => ∃ k, src (.inr k)=u ∧ dst (.inr k)=v) e f

inductive Key
  | scale
  | inv
  | rot (r c : Fin 3)
  | lin (r c : Fin 3)
  | trans (r : Fin 3)
  | axis (r : Fin 3)

abbrev Frame (B : Type) := Key → B
abbrev Gen (E L K : Type) := (Slot E L K × Key) ⊕ (E × Fin 2)
abbrev Data (E L K B : Type) := Gen E L K → B
variable {B I J E L K : Type} [CommRing B]

def sc (v : Frame B) := v .scale
def iv (v : Frame B) := v .inv
def rot (v : Frame B) : Mat3 B := Matrix.of (fun r c => v (.rot r c))
def lin (v : Frame B) : Mat3 B := Matrix.of (fun r c => v (.lin r c))
def tr (v : Frame B) : Vec B := fun r => v (.trans r)
def axis (v : Frame B) : Vec B := fun r => v (.axis r)
def cross23 (R : Mat3 B) : Vec B :=
  ![R 1 1*R 2 2-R 1 2*R 2 1,R 1 2*R 2 0-R 1 0*R 2 2,R 1 0*R 2 1-R 1 1*R 2 0]
def act (v : Frame B) (z : Vec B) := lin v *ᵥ z + tr v

def Good (v : Frame B) :=
  sc v * iv v = 1 ∧ lin v = sc v • rot v ∧ (rot v)ᵀ*rot v=1 ∧
    axis v=cross23 (rot v) ∧ (rot v 0) ⬝ᵥ axis v=1
def Compose (v w g : Frame B) :=
  sc w = sc v * sc g ∧ rot w = rot v * rot g ∧ tr w = act v (tr g)
def Camera (g : Frame B) := rot g=1 ∧ tr g=0

def frame (a : Data E L K B) (u : Slot E L K) : Frame B := fun k => a (.inl (u,k))
def vertex (a : Data E L K B) (e : E) := frame a (.inl e)
def link (a : Data E L K B) (l : Edge L K) := frame a (.inr l)
def ray (a : Data E L K B) (e : E) : Vec B := ![a (.inr (e,0)),a (.inr (e,1)),1]

def Valid (N : Network I J E L K) (a : Data E L K B) :=
  (∀ u, Good (frame a u)) ∧
  (∀ l, Compose (vertex a (N.src l)) (vertex a (N.dst l)) (link a l)) ∧
  (∀ l, Camera (link a (.inl l))) ∧
  (∀ k, ray a (N.src (.inr k)) = act (link a (.inr k)) (ray a (N.dst (.inr k))))

end OSG.DepthTree
