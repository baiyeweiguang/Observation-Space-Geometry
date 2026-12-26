import OSGFull.CostManyExpr
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany

abbrev Data (I : Type) := I → View
abbrev Wires (I : Type) := Set (Data I → ℝ)
abbrev Out (I : Type) := Finset I × Option (V3 × ℝ)
variable {I : Type}

def inputs (I : Type) : Wires I :=
  {f | (∃ i r c, f = fun a => (a i).U r c) ∨ (∃ i j, f = fun a => (a i).C j) ∨
    (∃ i, f = fun a => (a i).z) ∨ (∃ i j, f = fun a => (a i).y j)}

def extend (E : Wires I) (p : Data I → V3) : Wires I :=
  E ∪ Set.range (fun i a => p a i)

/-- Arithmetic decision tree. A saved vector costs all three coordinate
expressions once. A test pays for computing its scalar and one comparison;
the two continuations have a common worst-case budget. -/
inductive Run : Wires I → (Data I → Out I) → ℕ → Prop where
  | reject {E} (s : Finset I) : Run E (fun _ => (s,none)) 0
  | done {E} (s : Finset I) (p : Data I → V3) (v : Data I → ℝ) {n m}
      (hp : ∀ i, Expr E (fun a => p a i) n) (hv : Expr E v m) :
      Run E (fun a => (s,some (p a,v a))) (3*n+m)
  | save {E F n m} (p : Data I → V3) (hp : ∀ i, Expr E (fun a => p a i) n)
      (h : Run (extend E p) F m) : Run E F (3*n+m)
  | branch {E f G H n m} (hf : Expr E f n) (hg : Run E G m) (hh : Run E H m) :
      Run E (fun a => if f a = 0 then G a else H a) (n+1+m)
  | pad {E F n m} (h : Run E F n) (hn : n ≤ m) : Run E F m

variable {E : Wires I}
theorem saved (E : Wires I) (p : Data I → V3) (j : Fin 3) :
    Expr (extend E p) (fun a => p a j) 0 := .read (Or.inr ⟨j,rfl⟩)

theorem keep {p : Data I → V3} (h : inputs I ⊆ E) : inputs I ⊆ extend E p :=
  fun _ hf => Or.inl (h hf)

theorem rot_read (h : inputs I ⊆ E) (i : I) (j k : Fin 3) :
    Expr E (fun a => (a i).U j k) 0 := .read (h (Or.inl ⟨i,j,k,rfl⟩))

theorem center_read (h : inputs I ⊆ E) (i : I) (j : Fin 3) :
    Expr E (fun a => (a i).C j) 0 := .read (h (Or.inr (Or.inl ⟨i,j,rfl⟩)))

theorem depth_read (h : inputs I ⊆ E) (i : I) :
    Expr E (fun a => (a i).z) 0 := .read (h (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))

theorem pixel_read (h : inputs I ⊆ E) (i : I) (j : Fin 2) :
    Expr E (fun a => (a i).y j) 0 := .read (h (Or.inr (Or.inr (Or.inr ⟨i,j,rfl⟩))))

theorem ray_read (h : inputs I ⊆ E) (i : I) (j : Fin 3) :
    Expr E (fun a => ray (a i) j) 0 := by
  fin_cases j
  · exact pixel_read h i 0
  · exact pixel_read h i 1
  · exact .lit 1

theorem weight_expr (h : inputs I ⊆ E) (i : I) :
    Expr E (fun a => weight (a i)) 3 := by
  simp only [weight,pow_two,one_div]
  exact ((depth_read h i).mul (depth_read h i)).inv

theorem point_expr (h : inputs I ⊆ E) (i : I) (j : Fin 3) :
    Expr E (fun a => point (a i) j) 8 :=
  (center_read h i j).add ((depth_read h i).mul
    (dot_expr (E := E) (n := 0) (m := 0) (fun a : Data I => (a i).U j) (fun a : Data I => ray (a i)) (rot_read h i j) (ray_read h i)))

theorem rhs_expr (h : inputs I ⊆ E) (i : I) :
    Expr E (fun a => rhs (a i)) 7 :=
  (depth_read h i).add (dot_expr (E := E) (n := 0) (m := 0) (fun a : Data I => axis (a i)) (fun a : Data I => (a i).C)
    (fun j => rot_read h i j 2) (center_read h i))

end OSG.CostMany
