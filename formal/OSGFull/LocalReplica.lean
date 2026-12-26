import OSGFull.LocalDensity
open Matrix Module OSG.Four OSG.Border Filter ObsGeom
noncomputable section
namespace OSG.LocalFamily
variable {A B : Type}

def foldCell : Cell A B → Cell Unit Unit
  | .inl _ => .inl ()
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr (.inl _)) => .inr (.inr (.inl ()))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr ((),())))

theorem same_width (g : Cell A B) : width g = width (foldCell g) := by
  rcases g with _|a|b|⟨a,b⟩ <;> rfl

def foldRow (r : Row A B) : Row Unit Unit := ⟨foldCell r.1,Fin.cast (same_width r.1) r.2⟩
def foldId {n : ℕ} {K : Type} : Fin n ⊕ K → Fin n ⊕ Unit
  | .inl i => .inl i
  | .inr _ => .inr ()

def clone (s : Model Unit Unit) : Model A B :=
  (fun i => s.1 (foldId i),fun i => T s (foldId i),fun j => P s (foldId j))

theorem same_edge (r : Row A B) (u : Index) :
    (foldId (edgeOf r u).1,foldId (edgeOf r u).2) = edgeOf (foldRow r) u := by
  rcases r with ⟨_ | a | b | ⟨a,b⟩,i⟩ <;>
    simp [edgeOf,cameraLabel,pointLabel,foldRow,foldCell,foldId] <;> split_ifs <;> first | rfl | exact ⟨rfl,rfl⟩

theorem same_cloud (s : Model Unit Unit) (r : Row A B) (u : Index) :
    samples (clone s) (edgeOf r u) = samples s (edgeOf (foldRow r) u) := by
  rw [← same_edge]
  rfl

theorem same_column (g : Cell A B) (i j : Fin (width g)) :
    read ⟨g,i⟩ (column ⟨g,j⟩) = read (foldRow ⟨g,i⟩) (column (foldRow ⟨g,j⟩)) := by
  classical
  funext u l
  change column ⟨g,j⟩ (tile ⟨g,i⟩ u l) =
    column (foldRow ⟨g,j⟩) (tile (foldRow ⟨g,i⟩) u l)
  simp only [column,Pi.single_apply]
  rcases g with _|a|b|⟨a,b⟩ <;>
    simp [coord,tile,cameraLabel,pointLabel,foldRow,foldCell]

theorem same_pixels (s : Model Unit Unit) (r : Row A B) :
    read r (picture (samples (clone s))) = read (foldRow r) (picture (samples s)) ∧
    crop r (logZ (samples (clone s))) = crop (foldRow r) (logZ (samples s)) := by
  constructor
  · funext u k
    exact congrArg (fun a : V3 => a k.castSucc / a 2) (same_cloud s r u)
  · funext u
    exact congrArg (fun a : V3 => Real.log (a 2)) (same_cloud s r u)

theorem same_area (s : Model Unit Unit) (r : Row A B) :
    checkArea r (samples (clone s)) = checkArea (foldRow r) (samples s) := by
  simp only [checkArea,off,same_cloud]

end OSG.LocalFamily
