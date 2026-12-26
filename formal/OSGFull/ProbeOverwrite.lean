import OSGFull.ProbeChart
import OSGFull.ProbeVector
open Matrix Module ObsGeom Filter Set
open scoped Topology ContDiff
noncomputable section
namespace OSG.Probe
variable {C P : Type}

def overwrite (u : Boundary C P) (w : World C P) : World C P :=
  (w.1, fun i => (((u.1 i).1,(u.1 i).2,(w.2.1 i).1.2.2),(w.2.1 i).2),u.2)

theorem overwrite_coords (w : World C P) : overwrite (coords w) w = w := rfl

theorem coords_overwrite (u : Boundary C P) (w : World C P) :
    coords (overwrite u w) = u := rfl

theorem overwrite_continuous (w : World C P) :
    Continuous (fun u => overwrite u w) := by
  unfold overwrite
  fun_prop

abbrev Private (C P : Type) := Camera × World C P

def placed (u : Boundary C P) (z : Private C P) := overwrite (rectify u) z.2
def permitted (u : Boundary C P) (z : Private C P) := Chart u ∧ Admissible z.1 (placed u z)
def recorded (u : Boundary C P) (z : Private C P) := direct z.1 (placed u z)
def residual (y : Measurements C P) (u : Boundary C P) (z : Private C P) :=
  pixels (recorded u z) - pixels y

theorem actual {u : Boundary C P} (h : Calibrated u) {z : Private C P} (he : coords z.2 = u) :
    placed u z = z.2 := by
  rw [placed,h.rectify_eq,← he,overwrite_coords]

variable [Fintype C] [Fintype P] {u : Boundary C P} {z : Private C P}

theorem placed_cont (hu : Chart u) (z : Private C P) :
    ContinuousAt (fun v => placed v z) u :=
  (overwrite_continuous z.2).continuousAt.comp hu.analytic.continuousAt

theorem landmark_depth_cont (hu : Chart u) (z : Private C P) (j : P) (b : Bool) :
    ContinuousAt (fun v => view (refAt z.1 (placed v z) b) ((placed v z).2.2 j) 2) u := by
  change ContinuousAt (fun v => view (refAt z.1 z.2 b) ((placed v z).2.2 j) 2) u
  have hc : Continuous (fun w : World C P => view (refAt z.1 z.2 b) (w.2.2 j) 2) := by
    simp only [view,mulVec,dotProduct,Fin.sum_univ_three]
    fun_prop
  exact hc.continuousAt.comp (placed_cont hu z)

theorem attached_depth_cont (hu : Chart u) (z : Private C P) (i : C) (b : Bool) (k : Fin 8) :
    ContinuousAt (fun v => view (camera ((placed v z).2.1 i).1)
      (privateAt (placed v z) i b k) 2) u := by
  have hc : Continuous (fun w : World C P =>
      view (camera (w.2.1 i).1) (privateAt z.2 i b k) 2) := by
    simp only [view,camera,rotation,mulVec,dotProduct,Fin.sum_univ_three,Matrix.of_apply]
    fun_prop
  exact hc.continuousAt.comp (placed_cont hu z)

theorem positive_near {X : Type} [TopologicalSpace X] {u : X} {f : X → ℝ}
    (h : ContinuousAt f u) (he : 0 < f u) : ∀ᶠ v in 𝓝 u, 0 < f v :=
  h.eventually (lt_mem_nhds he)

omit [Fintype C] [Fintype P] in
theorem ref_placed (u : Boundary C P) (z : Private C P) (b : Bool) :
    refAt z.1 (placed u z) b = refAt z.1 z.2 b := rfl

omit [Fintype C] [Fintype P] in
theorem private_placed (u : Boundary C P) (z : Private C P) (i : C) (b : Bool) :
    privateAt (placed u z) i b = privateAt z.2 i b := rfl

theorem seen_change {a b c : Camera} {X : Tracks} (h : Seen a b X) (hc : Proper c.1)
    (hd : ∀ k, 0 < view c (X k) 2) : Seen a c X :=
  ⟨h.firstRot,hc,h.firstDepth,hd⟩

def cam_visible (u : Boundary C P) (z : Private C P) (i : C) (b : Bool) (k : Fin 8) :=
  0 < view (camera ((placed u z).2.1 i).1) (privateAt (placed u z) i b k) 2

def land_visible (u : Boundary C P) (z : Private C P) (j : P) (b : Bool) :=
  0 < view (refAt z.1 (placed u z) b) ((placed u z).2.2 j) 2

theorem cam_visible_near (h : permitted u z) (i : C) (b : Bool) (k : Fin 8) :
    ∀ᶠ v in 𝓝 u, cam_visible v z i b k :=
  positive_near (attached_depth_cont h.1 z i b k) ((h.2.attached i b).secondDepth k)

theorem land_visible_near (h : permitted u z) (j : P) (b : Bool) :
    ∀ᶠ v in 𝓝 u, land_visible v z j b :=
  positive_near (landmark_depth_cont h.1 z j b) (h.2.front j b)

omit [Fintype C] [Fintype P] in
theorem seen_at_change (h : permitted u z) {v : Boundary C P} (hv : Chart v)
    (i : C) (b : Bool) (hc : ∀ k, cam_visible v z i b k) :
    Seen (refAt z.1 (placed v z) b) (camera ((placed v z).2.1 i).1)
      (privateAt (placed v z) i b) := by
  have hs := h.2.attached i b
  rw [ref_placed,private_placed] at hs ⊢
  refine seen_change hs (hv.calibrated i) ?_
  rw [← private_placed v z i b]
  exact hc

omit [Fintype C] [Fintype P] in
theorem anchor_fixed (h : permitted u z) :
    Seen z.1 (camera z.2.1) z.2.1.2.2 := h.2.reference

omit [Fintype C] [Fintype P] in
theorem anchor_at (h : Seen z.1 (camera z.2.1) z.2.1.2.2) (v : Boundary C P) :
    Seen z.1 (camera (placed v z).1) (placed v z).1.2.2 := h

omit [Fintype C] [Fintype P] in
theorem allowed_change (h : permitted u z) {v : Boundary C P} (hv : Chart v)
    (hc : ∀ i b k, cam_visible v z i b k) (hp : ∀ j b, land_visible v z j b) :
    permitted v z :=
  ⟨hv,anchor_at (z := z) (anchor_fixed h) v,fun i b => seen_at_change h hv i b (hc i b),hp⟩

theorem permitted_near (h : permitted u z) : ∀ᶠ v in 𝓝 u, permitted v z := by
  have hc : ∀ᶠ v in 𝓝 u, ∀ i b k, cam_visible v z i b k :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr (cam_visible_near h i b)
  have hp : ∀ᶠ v in 𝓝 u, ∀ j b, land_visible v z j b :=
    eventually_all.mpr fun j => eventually_all.mpr (land_visible_near h j)
  exact (h.1.eventually.and (hc.and hp)).mono fun _ hv =>
    allowed_change h hv.1 hv.2.1 hv.2.2

theorem permitted_open (z : Private C P) : IsOpen {u | permitted u z} :=
  isOpen_iff_mem_nhds.mpr fun u h => permitted_near (u := u) (z := z) h

theorem recorded_cont (h : permitted u z) : ContinuousAt (fun v => recorded v z) u := by
  have hf : ContinuousAt (fun v => inFrame z.1 (placed v z)) u :=
    (frame_continuous z.1).continuousAt.comp (placed_cont h.1 z)
  have hg := (observe_smooth (physical_frame h.2)).continuousAt.comp (f := fun v => inFrame z.1 (placed v z)) (x := u) hf
  apply hg.congr
  filter_upwards [permitted_near h] with v hv
  exact observe_frame hv.2

theorem residual_cont (h : permitted u z) (y : Measurements C P) :
    ContinuousAt (fun v => residual y v z) u :=
  (pixels_continuous.continuousAt.comp (recorded_cont h)).sub continuousAt_const

end OSG.Probe
