import OSGFull.ProbeRegion
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {E C P D Q : Type}

theorem relative_scale (k : ℝ) {A : M3} (hA : Proper A) (d : V3)
    (U : M3) (x o : V3) :
    (U * Aᵀ) *ᵥ (k • (A *ᵥ x) + d - (k • (A *ᵥ o) + d)) =
      k • (U *ᵥ (x - o)) := by
  rw [add_sub_add_right_eq_sub,← smul_sub,← mulVec_sub,mulVec_smul,mulVec_mulVec,
    Matrix.mul_assoc,hA.1,Matrix.mul_one]

theorem graphVector_move (i : C ⊕ D) (j : P ⊕ Q) (u : Boundary C P) (v : Boundary D Q)
    (k : ℝ) {A : M3} (hA : Proper A) (d : V3) :
    graphVector i j (move k A d u) (move k A d v) = k • graphVector i j u v := by
  cases i <;> cases j <;> exact relative_scale k hA d _ _ _

theorem pixel_scale {k : ℝ} (hk : 0 < k) (x : V3) : pixel (k • x) = pixel x := by
  funext i
  simp only [pixel,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hk.ne']

variable (c : E → C ⊕ D) (p : E → P ⊕ Q) (y : E → Fin 2 → ℝ)
    {u : Boundary C P} {v : Boundary D Q}

theorem move_feasible (h : feasible c p v u) {k : ℝ} (hk : 0 < k) {A : M3}
    (hA : Proper A) (d : V3) :
    feasible c p (move k A d v) (move k A d (rectify u)) := by
  have hw := calibrated_move h.1.calibrated k hA d
  refine ⟨hw.chart,calibrated_move h.2.1 k hA d,fun e => ?_⟩
  rw [hw.rectify_eq,graphVector_move _ _ _ _ _ hA,Pi.smul_apply,smul_eq_mul]
  exact mul_pos hk (h.2.2 e)

variable [Fintype E]

theorem move_cost (h : Chart u) {k : ℝ} (hk : 0 < k) {A : M3}
    (hA : Proper A) (d : V3) (v : Boundary D Q) :
    graphCost c p y (move k A d v) (move k A d (rectify u)) = graphCost c p y v u := by
  have hw := calibrated_move h.calibrated k hA d
  unfold graphCost
  simp only [hw.rectify_eq,graphVector_move _ _ _ _ _ hA,pixel_scale hk]

variable [Fintype C] [Fintype P]

theorem region_physical : Exposure.Physical (Contact.data (region c p y)) := by
  constructor
  · intro u v a h
    exact h.1.1
  intro u w hw v a h
  obtain ⟨hu,k,A,d,hk,hA,rfl⟩ := hw
  exact ⟨move k A d v,move_feasible c p h.1 hk hA d,(move_cost c p y hu hk hA d v).trans h.2⟩

end OSG.Probe
