import OSGFull.ProbeChart
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe

variable {C P : Type}

/-- The similarity acts on camera centers and points by the same affine
    map and on world-to-camera rotations by the inverse right action. -/
def move (k : ℝ) (A : M3) (d : V3) (u : Boundary C P) : Boundary C P :=
  (fun i => (fun j l => (Matrix.of (u.1 i).1 * Aᵀ) j l,k • (A *ᵥ (u.1 i).2) + d),
    fun j => k • (A *ᵥ u.2 j) + d)

def Gauge (u v : Boundary C P) :=
  Chart u ∧ ∃ (k : ℝ) (A : M3) (d : V3), 0 < k ∧ Proper A ∧ v = move k A d (rectify u)

theorem calibrated_move {u : Boundary C P} (hu : Calibrated u)
    (k : ℝ) {A : M3} (hA : Proper A) (d : V3) : Calibrated (move k A d u) :=
  fun i => proper_product (hu i) (proper_transpose hA)

theorem Gauge.calibrated {u v : Boundary C P} (h : Gauge u v) : Calibrated v := by
  obtain ⟨hu,k,A,d,_,hA,rfl⟩ := h
  exact calibrated_move hu.calibrated k hA d

theorem Calibrated.gauge {u : Boundary C P} (h : Calibrated u) : Gauge u u := by
  refine ⟨h.chart,1,1,0,one_pos,by simp [Proper],?_⟩
  rw [h.rectify_eq]
  simp [move]

theorem match_point {a : Camera} (ha : Proper a.1) (b : Camera) (k : ℝ) (x : V3) :
    view (reversed a) (k • view b x) =
      k • ((a.1ᵀ * b.1) *ᵥ x) + (a.2 - k • ((a.1ᵀ * b.1) *ᵥ b.2)) := by
  change a.1ᵀ *ᵥ (k • (b.1 *ᵥ (x-b.2)) - -(a.1 *ᵥ a.2)) = _
  rw [sub_neg_eq_add,mulVec_add,mulVec_smul,mulVec_mulVec,mulVec_mulVec,ha.1,
    one_mulVec,mulVec_sub,smul_sub]
  abel

theorem match_coords {a : Camera} (ha : Proper a.1) (s : World C P)
    (b : Camera) (t : World C P) :
    let k := amount (inFrame a s).1 (inFrame b t).1
    let A := a.1ᵀ * b.1
    coords (matchTarget a s b t) = move k A (a.2 - k • (A *ᵥ b.2)) (coords t) := by
  intro k A
  refine Prod.ext (funext fun i => Prod.ext ?_ (match_point ha b k (t.2.1 i).1.2.1))
    (funext fun j => match_point ha b k (t.2.2 j))
  funext j l
  change ((rotation (t.2.1 i).1 * b.1ᵀ) * (a.1ᵀ)ᵀ) j l =
    (rotation (t.2.1 i).1 * (a.1ᵀ * b.1)ᵀ) j l
  rw [transpose_mul,Matrix.mul_assoc]

theorem match_gauge {a : Camera} {s : World C P} (ha : Admissible a s)
    (hs : Test (inFrame a s)) {b : Camera} {t : World C P}
    (ht : Admissible b t) (hn : (inFrame b t).1.2.1 ≠ 0)
    {u : Boundary C P} (hu : Chart u) (he : coords t = rectify u) :
    Gauge u (coords (matchTarget a s b t)) := by
  have hA := proper_product (proper_transpose ha.reference.firstRot) ht.reference.firstRot
  let k := amount (inFrame a s).1 (inFrame b t).1
  let A := a.1ᵀ * b.1
  refine ⟨hu,k,A,a.2 - k • (A *ᵥ b.2),amount_pos hs.refs hn,hA,?_⟩
  rw [← he]
  exact match_coords ha.reference.firstRot s b t

end OSG.Probe
