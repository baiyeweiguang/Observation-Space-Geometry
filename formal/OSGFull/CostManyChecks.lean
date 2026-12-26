import OSGFull.CostManyRun
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany
variable {I : Type} [Fintype I] {E : Wires I}

def residual (a : Data I) (x : V3) :=
  ∑ i, (project (a i) x 2 - (a i).z)^2

theorem residual_zero (a : Data I) (x : V3) : residual a x = 0 ↔ physical a x := by
  rw [residual,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [physical,mem_univ,true_implies,sq_eq_zero_iff,sub_eq_zero]

theorem residual_expr (h : inputs I ⊆ E) (p : Data I → V3)
    (hp : ∀ j, Expr E (fun a => p a j) 0) :
    Expr E (fun a => residual a (p a)) (Fintype.card I * 22) := by
  unfold residual
  refine sum_all _ (n := 21) (fun i => ?_)
  have hq : Expr E (fun a => project (a i) (p a) 2) 9 :=
    dot_expr (E := E) (n := 0) (m := 1) (fun a : Data I => axis (a i))
      (fun a : Data I => p a - (a i).C) (fun j => rot_read h i j 2)
      (fun j => (hp j).sub (center_read h i j))
  rw [show (fun a : Data I => (project (a i) (p a) 2 - (a i).z)^2) =
    (fun a => (project (a i) (p a) 2 - (a i).z)*(project (a i) (p a) 2 - (a i).z))
    by simp only [pow_two]]
  exact (hq.sub (depth_read h i)).mul (hq.sub (depth_read h i))

def eval (a : Data I) (x : V3) := energy (weight ∘ a) (point ∘ a) x

theorem eval_expr (h : inputs I ⊆ E) (p : Data I → V3)
    (hp : ∀ j, Expr E (fun a => p a j) 0) :
    Expr E (fun a => eval a (p a)) (Fintype.card I * 65) := by
  unfold eval energy
  refine sum_all _ (n := 64) (fun i => ?_)
  let f := fun a => p a - point (a i)
  have hf (j) : Expr E (fun a => f a j) 9 := (hp j).sub (point_expr h i j)
  exact (weight_expr h i).mul (dot_expr f f hf hf)

def checked (s : Finset I) (p : Data I → V3) (a : Data I) : Out I :=
  if residual a (p a) = 0 then (s,some (p a,eval a (p a))) else (s,none)

theorem checked_run (s : Finset I) (h : inputs I ⊆ E) (p : Data I → V3)
    (hp : ∀ j, Expr E (fun a => p a j) 0) :
    Run E (checked s p) (87 * Fintype.card I + 1) :=
  (Run.branch (residual_expr h p hp) (Run.done s p _ hp (eval_expr h p hp))
    ((Run.reject s).pad (Nat.zero_le _))).pad (by omega)

end OSG.CostMany
