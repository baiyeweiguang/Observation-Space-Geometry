import OSGFull.ExposureTransport
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {E C P D Q : Type}

/-- Ordinary calibrated reprojection on a graph. Each endpoint can be
    a boundary variable or a private variable. Parallel edges are allowed. -/
def graphVector (i : C ⊕ D) (j : P ⊕ Q) (u : Boundary C P) (v : Boundary D Q) : V3 :=
  let a := Sum.elim u.1 v.1 i
  Matrix.of a.1 *ᵥ (Sum.elim u.2 v.2 j - a.2)

variable (c : E → C ⊕ D) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ)

def feasible (v : Boundary D Q) (u : Boundary C P) :=
  Chart u ∧ Calibrated v ∧ ∀ e, 0 < graphVector (c e) (p e) (rectify u) v 2

def graphCost [Fintype E] (v : Boundary D Q) (u : Boundary C P) :=
  ∑ e, ∑ k, (pixel (graphVector (c e) (p e) (rectify u) v) k - y e k)^2

variable [Fintype C] [Fintype P]

theorem graphVector_smooth (i : C ⊕ D) (j : P ⊕ Q) (v : Boundary D Q) :
    ContDiff ℝ ω (fun u => graphVector i j u v) := by
  refine contDiff_pi.mpr fun k => ?_
  cases i <;> cases j <;>
    simp only [graphVector,Sum.elim_inl,Sum.elim_inr,mulVec,
      Matrix.of_apply,dotProduct,Fin.sum_univ_three] <;> fun_prop

theorem graph_coord {u : Boundary C P} (hu : Chart u)
    (i : C ⊕ D) (j : P ⊕ Q) (v : Boundary D Q) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun w => graphVector i j (rectify w) v k) u :=
  (contDiffAt_pi.mp ((graphVector_smooth i j v).contDiffAt.comp u hu.analytic) k).of_le (by simp)

variable [Fintype E]

theorem feasible_open (v : Boundary D Q) : IsOpen {u | feasible c p v u} := by
  rw [isOpen_iff_mem_nhds]
  intro u h
  change feasible c p v u at h
  have hf : ∀ᶠ w in 𝓝 u, ∀ e, 0 < graphVector (c e) (p e) (rectify w) v 2 :=
    eventually_all.mpr fun e =>
      (graph_coord h.1 (c e) (p e) v 2).continuousAt.eventually (lt_mem_nhds (h.2.2 e))
  filter_upwards [h.1.eventually,hf] with w hw hf'
  exact ⟨hw,h.2.1,hf'⟩

theorem graph_cost_smooth {v : Boundary D Q} {u : Boundary C P} (h : feasible c p v u) :
    ContDiffAt ℝ 2 (graphCost c p y v) u := by
  unfold graphCost
  apply ContDiffAt.sum
  intro e _
  apply ContDiffAt.sum
  intro k _
  have hd := graph_coord h.1 (c e) (p e) v
  exact (((hd k.castSucc).div (hd 2) (h.2.2 e).ne').sub contDiffAt_const).pow 2

def region : Contact.Region (Boundary C P) (Boundary D Q) where
  legal v := {u | feasible c p v u}
  cost := graphCost c p y
  openDomain := feasible_open c p
  regular := fun _ _ h => graph_cost_smooth c p y h
  nonneg := by
    intro v u _
    unfold graphCost
    positivity

end OSG.Probe
