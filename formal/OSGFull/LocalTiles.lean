import OSGFull.LocalTriangular
open Matrix Module OSG.Four
noncomputable section
namespace OSG.LocalFamily

abbrev Cell (A B : Type) := Unit ⊕ A ⊕ B ⊕ A × B
abbrev Camera (A : Type) := Fin 3 ⊕ A
abbrev Point (B : Type) := Fin 4 ⊕ B
abbrev Spot (A B : Type) := Camera A × Point B × Fin 2
abbrev Image (A B : Type) := Spot A B → ℝ
variable {A B : Type}

def width : Cell A B → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 3
  | .inr (.inr (.inr _)) => 2
def level : Cell A B → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3
abbrev Row (A B : Type) := Label (width (A := A) (B := B))

def cameraLabel : (g : Cell A B) → Fin (width g) → Fin 3 → Camera A
  | .inl _,_,j => .inl j
  | .inr (.inl a),i,j =>
      if j = 2 then .inr a else .inl (if j = 0 then 0 else if i.val = 0 then 1 else 2)
  | .inr (.inr (.inl _)),_,j => .inl j
  | .inr (.inr (.inr (a,_))),_,j => if j = 2 then .inr a else .inl (if j = 0 then 1 else 2)

def pointLabel : (g : Cell A B) → Fin (width g) → Fin 4 → Point B
  | .inl _,_,j => .inl j
  | .inr (.inl _),_,j => .inl j
  | .inr (.inr (.inl b)),i,j => if j = 3 then .inr b else
      .inl (if j = 0 then 0 else if j = 1 then (if i.val = 2 then 2 else 1)
        else if i.val = 0 then 2 else 3)
  | .inr (.inr (.inr (_,b))),i,j => if j = 3 then .inr b else
      .inl (if j = 0 then 0 else if j = 1 then 1 else if i.val = 0 then 2 else 3)

def coord : (g : Cell A B) → Fin (width g) → Spot A B
  | .inl _,_ => (.inl 0,.inl 0,0)
  | .inr (.inl a),i => (.inr a,.inl 0,if i.val = 0 then 0 else 1)
  | .inr (.inr (.inl b)),i =>
      (.inl (if i.val = 2 then 1 else 0),.inr b,if i.val = 1 then 1 else 0)
  | .inr (.inr (.inr (a,b))),i => (.inr a,.inr b,if i.val = 0 then 0 else 1)

def tile (r : Row A B) (u : Index) (j : Fin 2) : Spot A B :=
  (cameraLabel r.1 r.2 u.1, pointLabel r.1 r.2 u.2, j)

theorem disjoint (g k : Cell A B) (hl : level g ≤ level k) (hne : g ≠ k)
    (i : Fin (width g)) (j : Fin (width k)) (u : Index) (l : Fin 2) :
    tile ⟨g,i⟩ u l ≠ coord k j := by
  rcases g with _ | a | b | ⟨a,b⟩ <;> rcases k with _ | c | d | ⟨c,d⟩ <;>
    simp [level] at hl hne <;>
    simp [tile,coord,cameraLabel,pointLabel] <;> split_ifs <;> simp_all

variable [Fintype A] [Fintype B]

theorem count : Fintype.card (Row A B) =
    1 + 2*Fintype.card A + Fintype.card B*(3+2*Fintype.card A) := by
  simp [Row,Label,Cell,Fintype.card_sigma,Fintype.sum_sum_type,width]
  ring

theorem dimension : Fintype.card (Row A B) + 6*Fintype.card (Camera A) +
      3*Fintype.card (Point B) = finrank ℝ (Image A B) + 7 := by
  rw [count]
  simp [Camera,Point,Image,Spot]
  ring

def read (r : Row A B) : Image A B →L[ℝ] Pixel :=
  ContinuousLinearMap.pi fun u => ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (tile r u j)

def column (r : Row A B) : Image A B := by
  classical
  exact Pi.single (coord r.1 r.2) 1

omit [Fintype A] [Fintype B] in
theorem outside (g k : Cell A B) (hl : level g ≤ level k) (hne : g ≠ k)
    (i : Fin (width g)) (j : Fin (width k)) :
    read ⟨g,i⟩ (column ⟨k,j⟩) = 0 := by
  classical
  funext u l
  exact Pi.single_eq_of_ne (disjoint g k hl hne i j u l) _
end OSG.LocalFamily
