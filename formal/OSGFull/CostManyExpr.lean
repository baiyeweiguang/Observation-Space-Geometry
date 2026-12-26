import OSGFull.ManyScan
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany

/-- A straight-line scalar expression using only available wires. Inversion costs
a zero test and, on the nonzero branch, a division. Constants and reads are free. -/
inductive Expr {X : Type} (E : Set (X → ℝ)) : (X → ℝ) → ℕ → Prop where
  | read {f} : f ∈ E → Expr E f 0
  | lit (c : ℝ) : Expr E (fun _ => c) 0
  | add {f g n m} : Expr E f n → Expr E g m → Expr E (fun x => f x + g x) (n+m+1)
  | sub {f g n m} : Expr E f n → Expr E g m → Expr E (fun x => f x - g x) (n+m+1)
  | mul {f g n m} : Expr E f n → Expr E g m → Expr E (fun x => f x * g x) (n+m+1)
  | inv {f n} : Expr E f n → Expr E (fun x => (f x)⁻¹) (n+2)
  | pad {f n m} : Expr E f n → n ≤ m → Expr E f m

variable {X : Type} {E : Set (X → ℝ)} {ι : Type} {n m : ℕ}

theorem sum_expr (f : X → ι → ℝ) (s : Finset ι)
    (h : ∀ i, Expr E (fun x => f x i) n) :
    Expr E (fun x => ∑ i ∈ s, f x i) (s.card * (n+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty,zero_mul]; exact .lit _
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi]
    exact ((h i).add ih).pad (by rw [Nat.add_mul];omega)

theorem prod_expr (f : X → ι → ℝ) (s : Finset ι)
    (h : ∀ i, Expr E (fun x => f x i) n) :
    Expr E (fun x => ∏ i ∈ s, f x i) (s.card * (n+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,zero_mul]; exact .lit _
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    exact ((h i).mul ih).pad (by rw [Nat.add_mul];omega)

variable [Fintype ι]
theorem sum_all (f : X → ι → ℝ) (h : ∀ i, Expr E (fun x => f x i) n) :
    Expr E (fun x => ∑ i, f x i) (Fintype.card ι * (n+1)) := by
  simpa only [card_univ] using sum_expr f univ h

theorem dot_expr (f g : X → ι → ℝ)
    (hf : ∀ i, Expr E (fun x => f x i) n) (hg : ∀ i, Expr E (fun x => g x i) m) :
    Expr E (fun x => f x ⬝ᵥ g x) (Fintype.card ι * (n+m+1+1)) :=
  sum_all _ (fun i => (hf i).mul (hg i))

theorem det_expr [DecidableEq ι] (A : X → Matrix ι ι ℝ) (hc : Fintype.card ι ≤ 4)
    (h : ∀ i j, Expr E (fun x => A x i j) 6) :
    Expr E (fun x => (A x).det) 720 := by
  simp only [Matrix.det_apply']
  refine Expr.pad (sum_all _ (n := 29) fun σ => ?_) ?_
  · have hp := prod_expr (fun x i => A x (σ i) i) univ (fun i => h (σ i) i)
    rw [card_univ] at hp
    exact ((Expr.lit _).mul hp).pad (by omega)
  · rw [Fintype.card_perm]
    exact Nat.mul_le_mul_right 30 (show (Fintype.card ι).factorial ≤ 24 from Nat.factorial_le hc)

omit [Fintype ι] in
theorem gram_expr (A : X → Table ι) (h : ∀ i j, Expr E (fun x => A x i j) 0)
    (i j : ι) : Expr E (fun x => G (A x) i j) 6 :=
  dot_expr (fun x => A x i) (fun x => A x j) (h i) (h j)

theorem inverse_expr [DecidableEq ι] (A : X → Table ι) (hc : Fintype.card ι ≤ 4)
    (h : ∀ i j, Expr E (fun x => A x i j) 0)
    (i j : ι) : Expr E (fun x => (G (A x))⁻¹ i j) 1443 := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  refine (det_expr (fun x => G (A x)) hc (gram_expr A h)).inv.mul (det_expr _ hc ?_)
  intro k l
  by_cases e : k=j
  · simp only [e,Matrix.updateRow_self];exact (Expr.lit _).pad (by decide)
  · simp only [Matrix.updateRow_ne e];exact gram_expr A h _ _

end OSG.CostMany
