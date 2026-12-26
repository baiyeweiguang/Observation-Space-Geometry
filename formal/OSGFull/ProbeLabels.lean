import OSGFull.ProbeTransport
import OSGFull.ProbeExposure
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

abbrev AuxPoint (C : Type) := Fin 8 ⊕ C × Bool × Fin 8
abbrev ProbeEdge (C P : Type) := (Fin 8 × Bool) ⊕ (C × Bool × Fin 8 × Bool) ⊕ (P × Bool)
abbrev Aux (C : Type) (n : ℕ) := Boundary (Fin n × Bool) (Fin n × AuxPoint C)

variable {C P : Type} {n : ℕ}

def probeCam (n : ℕ) : Fin n × ProbeEdge C P → C ⊕ Fin n × Bool
  | (r,.inl (_,b)) => .inr (r,b)
  | (r,.inr (.inl (i,b,_,d))) => if d then .inl i else .inr (r,b)
  | (r,.inr (.inr (_,b))) => .inr (r,b)

def probePoint (n : ℕ) : Fin n × ProbeEdge C P → P ⊕ Fin n × AuxPoint C
  | (r,.inl (j,_)) => .inr (r,.inl j)
  | (r,.inr (.inl (i,b,j,_))) => .inr (r,.inr (i,b,j))
  | (_,.inr (.inr (j,_))) => .inl j

def probeIndex : ProbeEdge C P → Fin 2 → Index C P
  | .inl (i,b),k => .inl (i,b,k)
  | .inr (.inl (j,d,i,b)),k => .inr (.inl (j,d,i,b,k))
  | .inr (.inr (j,b)),k => .inr (.inr (j,b,k))

def cameraData (a : Camera) : (Fin 3 → V3) × V3 := (fun i j => a.1 i j,a.2)

def privatePoint (s : World C P) : AuxPoint C → V3
  | .inl j => s.1.2.2 j
  | .inr (i,b,j) => privateAt s i b j

def pack (z : Fin n → Private C P) : Aux C n :=
  (fun r => cameraData (refAt (z r.1).1 (z r.1).2 r.2),
    fun r => privatePoint (z r.1).2 r.2)

/-- The padding at shared coordinates is discarded by overwrite. -/
def unpack (w : Aux C n) : Fin n → Private C P := fun r =>
  let a := w.1 (r,false)
  let b := w.1 (r,true)
  ((Matrix.of a.1,a.2),
    (b.1,b.2,fun j => w.2 (r,.inl j)),
    (fun i => ((0,0,fun j => w.2 (r,.inr (i,false,j))),fun j => w.2 (r,.inr (i,true,j)))),
    fun _ => 0)

theorem pack_unpack (w : Aux C n) : pack (unpack (P := P) w) = w := by
  refine Prod.ext (funext ?_) (funext ?_)
  · rintro ⟨r,b⟩
    cases b <;> rfl
  · rintro ⟨r,j | ⟨i,b,j⟩⟩
    · rfl
    · cases b <;> rfl

def sensor (a : Camera) (s : World C P) : ProbeEdge C P → V3
  | .inl (j,b) => view (refAt a s b) (s.1.2.2 j)
  | .inr (.inl (i,b,j,d)) =>
      view (if d then camera (s.2.1 i).1 else refAt a s b) (privateAt s i b j)
  | .inr (.inr (j,b)) => view (refAt a s b) (s.2.2 j)

theorem sensor_pixel (a : Camera) (s : World C P) (e : ProbeEdge C P) (k : Fin 2) :
    pixel (sensor a s e) k = pixels (direct a s) (probeIndex e k) := by
  rcases e with ⟨j,b⟩ | (⟨i,b,j,d⟩ | ⟨j,b⟩) <;> rfl

theorem graph_sensor (u : Boundary C P) (z : Fin n → Private C P)
    (r : Fin n) (e : ProbeEdge C P) :
    graphVector (probeCam n (r,e)) (probePoint n (r,e)) u (pack z) =
      sensor (z r).1 (overwrite u (z r).2) e := by
  rcases e with ⟨j,b⟩ | (⟨i,b,j,d⟩ | ⟨j,b⟩)
  · cases b <;> rfl
  · cases d <;> cases b <;> rfl
  · cases b <;> rfl

end OSG.Probe
