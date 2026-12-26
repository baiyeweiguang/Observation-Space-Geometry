import OSGFull.CostManyRun
open Matrix ObsGeom OSG.Many Finset
noncomputable section
namespace OSG.CostMany
variable {I : Type} [Fintype I]

def centroid (a : Data I) := mean (weight ∘ a) (point ∘ a)

theorem centroid_expr (j : Fin 3) :
    Expr (inputs I) (fun a => centroid a j) (17*Fintype.card I + 3) := by
  have hW := sum_all (fun a : Data I => weight ∘ a)
    (E := inputs I) (n := 3) (fun i => weight_expr (Set.Subset.refl _) i)
  have hp := sum_all (fun (a : Data I) (i : I) => weight (a i) * point (a i) j)
    (E := inputs I) (n := 12) (fun i => (weight_expr (Set.Subset.refl _) i).mul
      (point_expr (Set.Subset.refl _) i j))
  simp only [centroid,mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Function.comp_apply,W]
  exact (hW.inv.mul hp).pad (by omega)

variable {R : Type} [Fintype R] [DecidableEq R]
def witness (j : R → I) (a : Data I) :=
  solve (selected (axes a) j) (offsets a ∘ j) (centroid a)

omit [Fintype I] in
theorem q_expr {E : Wires I} (h : inputs I ⊆ E) (j : R → I)
    (hc : Fintype.card R ≤ 3) (i : Fin 3) (r : R) :
    Expr E (fun a => Q (selected (axes a) j) i r) 4335 := by
  let A := fun a : Data I => selected (axes a) j
  have ha (u v) : Expr E (fun a => A a u v) 0 := rot_read h (j u) v 2
  have hi (u : R) := inverse_expr A (by omega) ha u r
  exact (dot_expr (fun a => (A a)ᵀ i) (fun a u => (G (A a))⁻¹ u r)
    (fun u => ha u i) hi).pad (by omega)

omit [Fintype R] [DecidableEq R] in
theorem gap_expr (j : R → I) (r : R) :
    Expr (extend (inputs I) centroid) (fun a =>
      discrepancy (selected (axes a) j) (offsets a ∘ j) (centroid a) r) 14 := by
  let E := extend (inputs I) centroid
  have h : inputs I ⊆ E := keep (Set.Subset.refl _)
  exact (rhs_expr h (j r)).sub (dot_expr (fun a : Data I => axis (a (j r))) centroid
    (n := 0) (m := 0) (E := E) (fun i => rot_read h (j r) i 2) (saved _ _))

theorem witness_expr (j : R → I) (hc : Fintype.card R ≤ 3) (i : Fin 3) :
    Expr (extend (inputs I) centroid) (fun a => witness j a i) 13054 := by
  let E := extend (inputs I) centroid
  have h : inputs I ⊆ E := keep (Set.Subset.refl _)
  let A := fun a : Data I => selected (axes a) j
  have he := dot_expr (fun a => Q (A a) i)
      (fun a => discrepancy (A a) (offsets a ∘ j) (centroid a))
      (q_expr h j hc i) (gap_expr j)
  exact ((saved (inputs I) centroid i).add he).pad (by omega)

end OSG.CostMany
